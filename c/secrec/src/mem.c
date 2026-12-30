#include "hard.h"

enum { OB_FOREIGN, OB_FUNC, OB_DATA, OB_SLOT, OB_HEAP, OB_PARAM, OB_RESULT };
enum { OF_ESCAPED = 1, OF_OPEN = 2, OF_EXPOSED = 4, OF_PLAIN = 8, OF_WEAVE = 16, OF_BLUR = 32, OF_KEEP = 64 };
enum { ANY = INT32_MIN, SPREAD = 24, PLAIN = 0, LIN = 1, MIX = 2, DATA_LIMIT = 1 << 26 };

typedef Vec(u64) Set;
typedef struct { i32 at; Set s; } Cell;
typedef struct {
  u8 kind, flags;
  u32 fn, ref, mod, up, form;
  u64 size, salt[2];
  double heat;
  Vec(Cell) cell;
} Obj;
typedef struct { u64 d, r; } Cong;
typedef struct {
  Set *val, *par, ret;
  Cong *cong;
  u32 *site, result, nval;
  bool reached;
} Info;
typedef struct { u32 g, r; } Align;

static Module *M;
static Fn *F;
static u32 Fi;
static Rng R;
static Vec(Obj) Ob;
static Info *Fx;
static VecU Sym_ob;
static bool Changed, Stale;
static u32 Late;
static bool Exact;
typedef struct { u32 fn, block, ins; } Spot;
static Vec(Spot) Puts, Calls;
static const u8 Width[] = {0, 1, 2, 4, 8, 16, 4, 8, 8};

static void *zalloc(size_t n) { return memset(xalloc(NULL, n), 0, n ? n : 1); }

static u64 gcd(u64 a, u64 b) {
  while (b) { u64 t = a % b; a = b, b = t; }
  return a;
}

static u32 set_ob(u64 x) { return (u32)(x >> 32); }
static i32 set_off(u64 x) { return (i32)((u32)x ^ 0x80000000u); }

static i32 norm(u32 o, i32 off) {
  u32 mod = Ob.p[o].mod;
  if (mod == 1) return 0;
  if (!mod || off == ANY) return off;
  i64 r = (i64)off % mod;
  return (i32)(r < 0 ? r + mod : r);
}

static void reduce(u32 o, u64 d) {
  u64 g = gcd(Ob.p[o].mod, d);
  if (g > 1u << 30) g = 1u << 30;
  if (g == Ob.p[o].mod) return;
  Ob.p[o].mod = (u32)g, Stale = Changed = true;
}

static u32 set_find(const Set *s, u64 x) {
  u32 lo = 0, hi = s->n;
  while (lo < hi) {
    u32 mid = (lo + hi) / 2;
    if (s->p[mid] < x) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

static bool set_has(const Set *s, u32 o) {
  u32 k = set_find(s, (u64)o << 32);
  return k < s->n && set_ob(s->p[k]) == o;
}

static void set_add(Set *s, u32 o, i64 far) {
  if (far != ANY && (far >= 1 << 30 || far <= -(1 << 30))) reduce(o, (u64)(far < 0 ? -far : far)), far = 0;
  i32 off = norm(o, (i32)far);
  u64 x = (u64)o << 32 | ((u32)off ^ 0x80000000u);
  u32 k = set_find(s, x);
  if (k < s->n && s->p[k] == x) return;
  vpush(*s, 0), Changed = true;
  memmove(s->p + k + 1, s->p + k, (s->n - 1 - k) * sizeof *s->p);
  s->p[k] = x;
  if (off == ANY) return;
  u32 a = k, b = k;
  while (a && set_ob(s->p[a - 1]) == o) a--;
  while (b + 1 < s->n && set_ob(s->p[b + 1]) == o) b++;
  if (b - a < SPREAD) return;
  u64 g = 0;
  for (u32 j = a; j < b; j++) if (set_off(s->p[j]) != ANY) g = gcd(g, (u64)((i64)set_off(s->p[j + 1]) - set_off(s->p[j])));
  if (g) reduce(o, g);
}

static void set_or(Set *d, const Set *s) {
  if (d == s || !s->n || (d->n == s->n && !memcmp(d->p, s->p, s->n * sizeof *s->p))) return;
  for (u32 k = 0; k < s->n; k++) set_add(d, set_ob(s->p[k]), set_off(s->p[k]));
}

static void set_smear(Set *d, const Set *s, bool foreign) {
  for (u32 k = 0; k < s->n; k++) if (set_ob(s->p[k]) || foreign) set_add(d, set_ob(s->p[k]), ANY);
}

static void set_shift(Set *d, const Set *s, Cong c, i64 sign) {
  for (u32 k = 0; k < s->n; k++) {
    u32 o = set_ob(s->p[k]);
    i64 off = set_off(s->p[k]);
    if (off == ANY) { set_add(d, o, ANY); continue; }
    if (c.d) reduce(o, c.d);
    i64 by = (i64)c.r;
    if (by > 1 << 30 || by < -(1 << 30)) reduce(o, (u64)(by < 0 ? -by : by)), by = 0;
    set_add(d, o, off + sign * by);
  }
}

static void set_renew(Set *s) {
  Set old = *s;
  *s = (Set){0};
  for (u32 k = 0; k < old.n; k++) set_add(s, set_ob(old.p[k]), set_off(old.p[k]));
  free(old.p);
}

static i32 cell_at(u32 o, i64 off) {
  u32 mod = Ob.p[o].mod;
  if (mod % 8) return 0;
  return (i32)(norm(o, (i32)off) >> 3);
}

static Set *cell(u32 o, i32 at) {
  Obj *b = Ob.p + o;
  u32 lo = 0, hi = b->cell.n;
  while (lo < hi) {
    u32 mid = (lo + hi) / 2;
    if (b->cell.p[mid].at < at) lo = mid + 1;
    else hi = mid;
  }
  if (lo < b->cell.n && b->cell.p[lo].at == at) return &b->cell.p[lo].s;
  vpush(b->cell, (Cell){0});
  memmove(b->cell.p + lo + 1, b->cell.p + lo, (b->cell.n - 1 - lo) * sizeof *b->cell.p);
  b->cell.p[lo] = (Cell){.at = at};
  return &b->cell.p[lo].s;
}

static void renew(void) {
  while (Stale) {
    Stale = false;
    for (u32 k = 0; k < M->fn.n; k++) {
      for (u32 v = 0; v < Fx[k].nval; v++) if (Fx[k].val[v].n) set_renew(Fx[k].val + v);
      for (u32 a = 0; a < M->sig.p[M->fn.p[k].sig].narg; a++) set_renew(Fx[k].par + a);
      set_renew(&Fx[k].ret);
    }
    for (u32 o = 0; o < Ob.n; o++) {
      u32 n = Ob.p[o].cell.n;
      Cell *old = Ob.p[o].cell.p;
      Ob.p[o].cell.p = NULL, Ob.p[o].cell.n = Ob.p[o].cell.cap = 0;
      for (u32 k = 0; k < n; k++) set_or(cell(o, cell_at(o, (i64)old[k].at * 8)), &old[k].s), free(old[k].s.p);
      free(old);
    }
  }
}

static u32 new_ob(u8 kind, u32 fn, u32 ref, u64 size) {
  vpush(Ob, ((Obj){.kind = kind, .fn = fn, .ref = ref, .size = size, .up = Ob.n, .mod = kind <= OB_FUNC}));
  return Ob.n - 1;
}

static bool private_data(const Sym *y) { return y->kind == SYM_STR || ((y->kind == SYM_DATA || y->kind == SYM_TLS) && y->flags & SYM_PRIVATE && y->size); }

static void write_cells(u32 o, i64 off, u32 w, const Set *in, bool whole);

static u32 sym_ob(u32 s) {
  while (Sym_ob.n <= s) vpush(Sym_ob, NONE);
  if (Sym_ob.p[s] != NONE) return Sym_ob.p[s];
  const Sym *y = M->sym.p + s;
  if (y->kind == SYM_FUNC) return Sym_ob.p[s] = y->fn == NONE || !M->fn.p[y->fn].blk.n ? 0 : new_ob(OB_FUNC, y->fn, s, 0);
  if (!private_data(y)) return Sym_ob.p[s] = 0;
  u32 o = new_ob(OB_DATA, NONE, s, y->size);
  if (y->kind != SYM_STR && !(y->flags & (SYM_IMAGE | SYM_RELOC))) Ob.p[o].flags |= OF_OPEN;
  while (Sym_ob.n <= s) vpush(Sym_ob, NONE);
  Sym_ob.p[s] = o;
  for (u32 k = 0; k < y->nrel; k++) {
    Set t = {0};
    set_add(&t, sym_ob(y->rel[k].sym), y->rel[k].add), write_cells(o, y->rel[k].off, 8, &t, true), free(t.p);
  }
  return o;
}

static void mark(u32 o, u8 flag) {
  if ((Ob.p[o].flags & flag) == flag) return;
  Ob.p[o].flags |= flag, Changed = true;
}

static void escape(const Set *s) {
  for (u32 k = 0; k < s->n; k++) if (set_ob(s->p[k])) mark(set_ob(s->p[k]), OF_ESCAPED);
}
static void expose(const Set *s) {
  for (u32 k = 0; k < s->n; k++) if (set_ob(s->p[k])) mark(set_ob(s->p[k]), OF_EXPOSED);
}

static i64 touch(u32 o, i64 off) {
  if (off != ANY) return off;
  reduce(o, 1);
  return 0;
}

static void read_cells(u32 o, i64 off, u32 w, Set *out, bool whole) {
  if (!o || Ob.p[o].flags & (OF_ESCAPED | OF_OPEN)) { if (whole) set_add(out, 0, 0); if (!o) return; }
  off = touch(o, off);
  i32 done = INT32_MAX;
  for (i64 c = off >> 3; c <= (off + w - 1) >> 3; c++) {
    i32 at = cell_at(o, c * 8);
    if (at == done) continue;
    done = at;
    const Set *s = cell(o, at);
    if (whole) set_or(out, s);
    else set_smear(out, s, false);
  }
}

static void write_cells(u32 o, i64 off, u32 w, const Set *in, bool whole) {
  if (!o) { escape(in); return; }
  if (!in->n) return;
  off = touch(o, off);
  if (!Exact) mark(o, OF_BLUR);
  for (i64 c = off >> 3; c <= (off + w - 1) >> 3; c++) {
    Set *s = cell(o, cell_at(o, c * 8));
    if (whole) set_or(s, in);
    else set_smear(s, in, false);
  }
}

static void copy_pair(u32 d, i64 doff, u32 s, i64 soff, u64 n) {
  if (!s || Ob.p[s].flags & (OF_ESCAPED | OF_OPEN)) { if (d) mark(d, OF_OPEN); if (!s) return; }
  soff = touch(s, soff);
  if (d) doff = touch(d, doff);
  u32 count = Ob.p[s].cell.n, mod = Ob.p[s].mod;
  Cell *got = Ob.p[s].cell.p;
  if (s == d && count) {
    got = xalloc(NULL, count * sizeof *got);
    for (u32 k = 0; k < count; k++) {
      got[k] = Ob.p[s].cell.p[k];
      size_t bytes = got[k].s.n * sizeof *got[k].s.p;
      if (bytes) got[k].s.p = memcpy(xalloc(NULL, bytes), got[k].s.p, bytes);
    }
  }
  for (u32 k = 0; k < count; k++) {
    if (!got[k].s.n) continue;
    i64 at = (i64)got[k].at * 8 - soff;
    if (!d) escape(&got[k].s);
    else if (!mod) {
      if (at + 7 >= 0 && (at < 0 || (u64)at < n)) write_cells(d, doff + at, 8, &got[k].s, true);
    } else {
      at %= mod;
      if (at < 0) at += mod;
      if (n / mod > 32) reduce(d, mod);
      for (i64 x = at - mod; x < (i64)MIN(n, (u64)mod * 33); x += mod) if (x + 7 >= 0) {
        write_cells(d, doff + x, 8, &got[k].s, true);
        if (Ob.p[d].mod && !(mod % Ob.p[d].mod)) break;
      }
    }
    if (s == d) free(got[k].s.p);
  }
  if (s == d && count) free(got);
}

static void copy_cells(const Set *d, const Set *s, u64 n) {
  for (u32 i = 0; i < d->n; i++)
    for (u32 j = 0; j < s->n; j++) copy_pair(set_ob(d->p[i]), set_off(d->p[i]), set_ob(s->p[j]), set_off(s->p[j]), n);
}

static u64 lowbit(u64 x) { return x & -x; }
static u64 mag(u64 x) { return (i64)x < 0 ? -x : x; }
static u64 cap(u128 d) {
  if (!(d >> 40)) return (u64)d;
  u64 low = (u64)d ? lowbit((u64)d) : 1ull << 40;
  return MIN(low, 1ull << 40);
}

static Cong cong_make(u64 d, u64 r) {
  if (d && mag(r) >> 62) d = lowbit(d);
  return (Cong){d, d ? (u64)((i64)r % (i64)d) : r};
}

static Cong cong_join(Cong a, Cong b) {
  u64 g = gcd(gcd(a.d, b.d), mag(a.r - b.r));
  if (mag(a.r) >> 62 || mag(b.r) >> 62) g = lowbit(g);
  return cong_make(cap(g), a.r);
}

static Cong cong_mul(Cong a, Cong b) {
  __int128 p = (__int128)(i64)a.r * (i64)b.r;
  u64 d = gcd(gcd(cap((u128)a.d * b.d), cap((u128)a.d * mag(b.r))), cap((u128)b.d * mag(a.r)));
  if (p != (i64)p) d = lowbit(d);
  return cong_make(d, (u64)p);
}

static Cong cong_fit(Cong c, u8 ty) {
  u32 bits = ty == T_PTR ? 64 : 8u * Width[ty];
  if (bits >= 64) return c;
  if (!c.d) return (Cong){0, c.r & ((1ull << bits) - 1)};
  u64 d = lowbit(c.d);
  if (d >> bits) d = 1ull << (bits - 1);
  return (Cong){d, c.r & (d - 1)};
}

static bool cong_step(u32 v) {
  const Ins *i = F->ins.p + v;
  Cong *t = Fx[Fi].cong, a = i->a ? t[i->a] : (Cong){1, 0}, b = i->b ? t[i->b] : (Cong){1, 0}, c = {1, 0};
  bool ka = i->a && a.d == ~0ull, kb = i->b && b.d == ~0ull;
  if (i->ty < T_I8 || i->ty > T_I64) return false;
  switch (i->op) {
  case OP_CONST: c = (Cong){0, i->imm}; break;
  case OP_COPY: c = a; break;
  case OP_ZEXT: case OP_TRUNC: if (ka) return false; c = a; break;
  case OP_SEXT:
    if (ka) return false;
    c = a;
    if (!a.d) c.r = (u64)((i64)(a.r << (64 - 8 * Width[F->ins.p[i->a].ty])) >> (64 - 8 * Width[F->ins.p[i->a].ty]));
    break;
  case OP_ADD: case OP_SUB:
    if (ka || kb) return false;
    c = cong_make(gcd(a.d, b.d), i->op == OP_ADD ? a.r + b.r : a.r - b.r);
    if (c.d && (mag(a.r) >> 62 || mag(b.r) >> 62)) c = cong_make(lowbit(c.d), c.r);
    break;
  case OP_MUL:
    if (ka || kb) return false;
    c = cong_mul(a, b);
    break;
  case OP_NEG: case OP_NOT:
    if (ka) return false;
    c = cong_make(a.d, -a.r - (i->op == OP_NOT));
    break;
  case OP_SHL:
    if (ka || kb) return false;
    if (!b.d && b.r < 40) c = cong_mul(a, (Cong){0, 1ull << b.r});
    break;
  case OP_AND: {
    if (ka || kb) return false;
    u64 m = !b.d ? b.r : !a.d ? a.r : 1;
    if (!a.d && !b.d) c = (Cong){0, a.r & b.r};
    else if (m && !(m & 1)) c = (Cong){lowbit(m), 0};
    break;
  }
  case OP_SELECT: a = b, ka = kb, b = t[i->c], kb = b.d == ~0ull;
    if (ka && kb) return false;
    c = ka ? b : kb ? a : cong_join(a, b);
    break;
  case OP_PHI: {
    bool any = false;
    for (u32 k = 1; k < i->nlist; k += 2) {
      Cong x = t[F->pool.p[i->list + k]];
      if (x.d == ~0ull) continue;
      c = any ? cong_join(c, x) : x, any = true;
    }
    if (!any) return false;
    break;
  }
  default: break;
  }
  c = cong_fit(c, i->ty);
  if (t[v].d != ~0ull) c = cong_join(t[v], c);
  if (t[v].d == c.d && t[v].r == c.r) return false;
  return t[v] = c, true;
}

static void find_congs(void) {
  Fx[Fi].cong = xalloc(NULL, F->ins.n * sizeof *Fx->cong);
  memset(Fx[Fi].cong, 255, F->ins.n * sizeof *Fx->cong);
  for (bool again = true; again;) {
    again = false;
    for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) again |= cong_step(F->blk.p[b].ins.p[k]);
  }
  for (u32 v = 0; v < F->ins.n; v++) if (Fx[Fi].cong[v].d == ~0ull) Fx[Fi].cong[v] = (Cong){1, 0};
}

typedef struct { u32 addr, value, bytes, lanes; bool store; int8_t lane[64]; } Weave;

static bool weave_op(const Fn *f, const Ins *i, Weave *w) {
  if (i->op != OP_NATIVE || !i->text || i->flags & (IF_PURE | IF_VOLATILE)) return false;
  const char *s = strstr(i->text, "__builtin_neon_v"), *t = i->text;
  if (!s || strstr(s + 1, "__builtin_neon_v")) return false;
  s += 16;
  bool store = !strncmp(s, "st", 2);
  if (!store && strncmp(s, "ld", 2)) return false;
  u32 vecs = (u32)s[2] - '0', bits = 0, count = 0, group = 1, per = 1, lane = 0;
  if (vecs < 1 || vecs > 4) return false;
  s += 3;
  bool one = strstr(s, "_lane_") && strstr(s, "_lane_") < strchr(s, '('), dup = strstr(s, "_dup_") && strstr(s, "_dup_") < strchr(s, '(');
  const char *x = strstr(s, "_x");
  if (x && x < strchr(s, '(') && x[2] >= '2' && x[2] <= '4') per = (u32)x[2] - '0';
  for (; *t && !bits; t++)
    if (*t == 'x' && t > i->text && t[-1] >= '0' && t[-1] <= '9' && t[1] >= '0' && t[1] <= '9') {
      const char *a = t;
      while (a > i->text && a[-1] >= '0' && a[-1] <= '9') a--;
      if (a < i->text + 3 || (strncmp(a - 3, "int", 3) && strncmp(a - 3, "oat", 3))) continue;
      char *end;
      bits = (u32)strtoul(a, &end, 10), count = (u32)strtoul(end + 1, &end, 10);
      if (*end == 'x') group = (u32)strtoul(end + 1, &end, 10);
    }
  if ((bits != 32 && bits != 64) || group != vecs * per || count * bits * group > 512 || !count) return false;
  if (one) {
    const char *e = strchr(s, ')');
    for (const char *p = s; (p = strchr(p, ',')); p++) e = p;
    while (e > s && (e[-1] < '0' || e[-1] > '9')) e--;
    while (e > s && e[-1] >= '0' && e[-1] <= '9') e--;
    lane = (u32)strtoul(e, NULL, 10);
    if (lane >= count) return false;
  }
  *w = (Weave){.store = store, .lanes = count * group * bits / 32};
  u32 u = bits / 32, elems = one || dup ? vecs : count * group;
  w->bytes = elems * bits / 8;
  for (u32 v = 0; v < group; v++)
    for (u32 e = 0; e < count; e++) {
      i32 from = dup ? (i32)v : one ? e == lane ? (i32)v : -1 : per > 1 ? (i32)(v * count + e) : (i32)(e * vecs + v);
      for (u32 q = 0; q < u; q++) w->lane[(v * count + e) * u + q] = (int8_t)(from < 0 ? -1 : from * (i32)u + (i32)q);
    }
  for (u32 k = 0; k < i->nlist; k++) {
    u32 a = f->pool.p[i->list + k];
    if (f->ins.p[a].ty == T_PTR) { if (w->addr) return false; w->addr = a; }
    else if (f->ins.p[a].ty == T_NAT) { if (w->value) return false; w->value = a; }
  }
  return w->addr && (!store || w->value) && (store || i->ty == T_NAT);
}

typedef struct { const char *name, *spec; } Ext;
static const Ext Exts[] = {
  {"write", ". r2 . >."}, {"pwrite", ". r2 . . >."}, {"read", ". w2 . >."}, {"pread", ". w2 . . >."},
  {"send", ". r2 . . >."}, {"recv", ". w2 . . >."},
  {"fwrite", "r1*2 . . . >."}, {"fread", "w1*2 . . . >."}, {"fputs", "s . >."}, {"puts", "s >."}, {"perror", "s >."},
  {"fopen", "s s >u"}, {"open", "s . . >."}, {"creat", "s . >."}, {"remove", "s >."}, {"unlink", "s >."},
  {"rename", "s s >."}, {"access", "s . >."}, {"mkdir", "s . >."}, {"rmdir", "s >."}, {"chdir", "s >."},
  {"mkstemp", "z >."}, {"stat", "s e >."}, {"lstat", "s e >."}, {"statvfs", "s e >."}, {"opendir", "s >u"},
  {"fgets", "W1 . . >i0"}, {"strlen", "s >."}, {"strcmp", "s s >."}, {"strcasecmp", "s s >."}, {"strcoll", "s s >."},
  {"strncmp", "S2 S2 . >."}, {"strncasecmp", "S2 S2 . >."}, {"strnlen", "S1 . >."}, {"memcmp", "m2 m2 . >."},
  {"strchr", "s . >i0"}, {"strrchr", "s . >i0"}, {"strstr", "s s >i0"}, {"strpbrk", "s s >i0"}, {"memchr", "m2 . . >i0"},
  {"strspn", "s s >."}, {"strcspn", "s s >."}, {"strncpy", "W2 S2 . >=0"},
  {"strtol", "s p . >."}, {"strtoul", "s p . >."}, {"strtoll", "s p . >."}, {"strtoull", "s p . >."},
  {"strtod", "s p >."}, {"strtof", "s p >."}, {"atoi", "s >."}, {"atol", "s >."}, {"atoll", "s >."}, {"atof", "s >."},
  {"getenv", "s >u"}, {"system", "s >."}, {"setenv", "s s . >."}, {"unsetenv", "s >."},
  {"printf", "f >."}, {"fprintf", ". f >."}, {"dprintf", ". f >."}, {"snprintf", "W1 . f >."}, {"sprintf", "e f >."},
  {"__snprintf_chk", "W1 . . . f >."}, {"__sprintf_chk", "e . . f >."}, {"__printf_chk", ". f >."}, {"__fprintf_chk", ". . f >."},
  {"syslog", ". f >."}, {"time", "o8 >."}, {"clock_gettime", ". o16 >."}, {"gettimeofday", "o16 . >."},
  {"pthread_create", "o8 . c3 . >."}, {"pthread_join", ". . >."}, {"thrd_create", "o8 c2 . >."}, {"dispatch_async_f", ". . c1 >."},
  {"free", ". >."}, {"munmap", ". . >."}, {"madvise", ". . . >."}, {"msync", ". . . >."}, {"mlock", ". . >."}, {"munlock", ". . >."},
  {"ftruncate", ". . >."}, {"close", ". >."}, {"fsync", ". >."}, {"posix_fallocate", ". . . >."}, {"lseek", ". . . >."},
  {"exit", ". >."}, {"_exit", ". >."}, {"abort", ">."}, {"sysconf", ". >."}, {"getpid", ">."}, {"usleep", ". >."}, {"sleep", ". >."},
  {"putchar", ". >."}, {"putc", ". . >."}, {"fputc", ". . >."}, {"getc", ". >."}, {"fgetc", ". >."}, {"getchar", ">."},
  {"fflush", ". >."}, {"fclose", ". >."}, {"ferror", ". >."}, {"feof", ". >."}, {"fileno", ". >."}, {"isatty", ". >."},
};
static const Ext Makers[] = {
  {"malloc", "."}, {"calloc", "."}, {"realloc", "."}, {"aligned_alloc", "."}, {"valloc", "."}, {"mmap", "."}, {"strdup", "."},
};
static const Ext Movers[] = {
  {"memcpy", "2"}, {"memmove", "2"}, {"memset", "2"}, {"__memcpy_chk", "2"}, {"__memmove_chk", "2"}, {"__memset_chk", "2"},
  {"strcpy", "s"}, {"__strcpy_chk", "s"}, {"strcat", "s"}, {"__strcat_chk", "s"}, {"bzero", "z"},
};

static const char *callee_name(const Ins *i) {
  if (i->op != OP_CALL) return NULL;
  const Sym *y = M->sym.p + i->sym;
  if (y->kind != SYM_FUNC || y->fn != NONE || !y->name) return NULL;
  return !strncmp(y->name, "__builtin_", 10) ? y->name + 10 : y->name;
}
static const char *spec_of(const Ext *t, u32 n, const char *name) {
  if (name) for (u32 k = 0; k < n; k++) if (!strcmp(t[k].name, name)) return t[k].spec;
  return NULL;
}
#define SPEC(table, name) spec_of(table, LEN(table), name)

typedef struct { char kind; u32 a, b; } Region;

static Region region(const char *spec, u32 k) {
  for (; k && *spec; spec++) if (*spec == ' ') k--;
  Region r = {*spec, NONE, NONE};
  char *e;
  if (!*spec || *spec == '>') return (Region){0, NONE, NONE};
  if (spec[1] >= '0' && spec[1] <= '9') r.a = (u32)strtoul(spec + 1, &e, 10), r.b = *e == '*' ? (u32)strtoul(e + 1, NULL, 10) : NONE;
  return r;
}

static bool formats(const Set *fmt, u32 nth, char *kind) {
  *kind = 0;
  for (u32 k = 0; k < fmt->n; k++) {
    const Obj *o = Ob.p + set_ob(fmt->p[k]);
    const Sym *y = o->kind == OB_DATA ? M->sym.p + o->ref : NULL;
    if (!y || !y->bytes || set_off(fmt->p[k]) || (y->kind == SYM_STR ? y->elem != 1 : (y->flags & (SYM_IMAGE | SYM_CONST)) != (SYM_IMAGE | SYM_CONST))) return false;
    const char *s = (const char *)y->bytes, *end = s + y->size;
    char got = '.';
    u32 at = 0;
    if (!memchr(s, 0, y->size)) return false;
    for (; s < end && *s; s++) {
      if (*s != '%') continue;
      if (*++s == '%') continue;
      bool stop = false;
      while (*s && strchr("-+ #0123456789.*'", *s)) {
        if (*s == '$') return false;
        stop |= *s == '.';
        if (*s++ == '*') at++;
      }
      if (*s == '$') return false;
      bool wide = false;
      while (*s && strchr("hlqjztL", *s)) wide |= *s++ == 'l';
      if (!*s) return false;
      if (at == nth) got = *s == 's' && !stop && !wide ? 's' : strchr("diouxXcaAeEfFgGp", *s) && *s ? '.' : 'e';
      at++;
    }
    if (*kind && *kind != got) return false;
    *kind = got;
  }
  return *kind;
}

static u32 arg_of(const Fn *f, const Ins *i, u32 k) { return k < i->nlist ? f->pool.p[i->list + k] : 0; }
static bool const_of(const Fn *f, u32 v, u64 *x) {
  while (v && f->ins.p[v].op == OP_COPY) v = f->ins.p[v].a;
  if (!v || f->ins.p[v].op != OP_CONST) return false;
  return *x = f->ins.p[v].imm, true;
}

static Region arg_region(const Fn *f, u32 fi, const Ins *i, const char *spec, u32 k) {
  Region r = region(spec, k);
  if (r.kind == 'f') return (Region){'s', NONE, NONE};
  if (r.kind) return r;
  for (u32 at = 0; at < k; at++) {
    if (region(spec, at).kind != 'f') continue;
    char kind;
    return (Region){formats(Fx[fi].val + arg_of(f, i, at), k - at - 1, &kind) ? kind : 'e', NONE, NONE};
  }
  return (Region){'e', NONE, NONE};
}

static u64 region_size(const Fn *f, const Ins *i, Region r) {
  u64 a, b = 1;
  if (r.kind == 'o') return r.a;
  if (r.kind == 'p') return 8;
  if (r.a == NONE || !const_of(f, arg_of(f, i, r.a), &a) || (r.b != NONE && !const_of(f, arg_of(f, i, r.b), &b))) return ~0ull >> 2;
  return a * b;
}

static bool fd_uses(const Fn *f, u32 v, bool stores);

static bool cell_uses(u32 sym) {
  for (u32 k = 0; k < M->fn.n; k++) {
    const Fn *f = M->fn.p + k;
    for (u32 b = 0; b < f->blk.n; b++)
      for (u32 j = 0; j < f->blk.p[b].ins.n; j++) {
        u32 v = f->blk.p[b].ins.p[j];
        const Ins *i = f->ins.p + v;
        u32 *use[256], n = ir_uses((Fn *)f, (Ins *)i, use, 256);
        if (n > 256) return false;
        for (u32 q = 0; q < n; q++) {
          const Ins *a = f->ins.p + *use[q];
          if (a->op != OP_ADDR || a->sym != sym) continue;
          if (i->op == OP_LOAD && i->ty == T_I32) { if (!fd_uses(f, v, false)) return false; }
          else if (i->op != OP_STORE || use[q] != &i->a) return false;
        }
      }
  }
  return true;
}

static bool fd_uses(const Fn *f, u32 v, bool stores) {
  static const char *const fine[] = {"close", "ftruncate", "fcntl", "posix_fallocate", "mmap", "fsync"};
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 j = 0; j < f->blk.p[b].ins.n; j++) {
      const Ins *i = f->ins.p + f->blk.p[b].ins.p[j];
      u32 *use[256], n = ir_uses((Fn *)f, (Ins *)i, use, 256);
      bool hit = n > 256;
      for (u32 q = 0; q < MIN(n, 256); q++) hit |= *use[q] == v;
      if (!hit || (i->op >= OP_EQ && i->op <= OP_SLE)) continue;
      if (i->op == OP_STORE && stores && i->b == v && f->ins.p[i->a].op == OP_ADDR && private_data(M->sym.p + f->ins.p[i->a].sym) &&
          cell_uses(f->ins.p[i->a].sym)) continue;
      const char *name = callee_name(i);
      bool ok = false;
      for (u32 q = 0; name && q < LEN(fine); q++) ok |= !strcmp(name, fine[q]);
      if (!ok) return false;
      u64 cmd;
      if (!strcmp(name, "fcntl") && (!const_of(f, arg_of(f, i, 1), &cmd) || !cmd || cmd == 67)) return false;
    }
  return true;
}

static bool fresh_map(const Fn *f, const Ins *i) {
  u64 prot, flags;
  if (i->nlist != 6 || !const_of(f, arg_of(f, i, 2), &prot) || !const_of(f, arg_of(f, i, 3), &flags)) return false;
#ifdef __APPLE__
  enum { ANON = 0x1000 };
#else
  enum { ANON = 0x20 };
#endif
  if ((prot & 7) != 3 || flags & 0x10) return false;
  if (flags & ANON) return true;
  u32 fd = arg_of(f, i, 4);
  u64 off;
  const char *name = callee_name(f->ins.p + fd);
  if (!name || strcmp(name, "mkstemp") || !const_of(f, arg_of(f, i, 5), &off) || off || !fd_uses(f, fd, true)) return false;
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 j = 0; j < f->blk.p[b].ins.n; j++) {
      const Ins *t = f->ins.p + f->blk.p[b].ins.p[j];
      name = callee_name(t);
      if (!name) continue;
      u32 at = !strcmp(name, "ftruncate") ? 1 : !strcmp(name, "posix_fallocate") ? 2 : 0;
      if (at && arg_of(f, t, 0) == fd && arg_of(f, t, at) == arg_of(f, i, 1)) return true;
    }
  return false;
}

static bool same_home(const Set *a, const Set *b) {
  for (u32 k = 0; k < a->n; k++) if (set_has(b, set_ob(a->p[k]))) return true;
  return !b->n;
}

static u32 site(u32 v, u8 kind, u64 size) {
  Info *x = Fx + Fi;
  if (!x->site[v]) x->site[v] = new_ob(kind, Fi, v, size), Changed = true;
  return x->site[v];
}

static void reach(u32 fn) {
  if (!Fx[fn].reached) Fx[fn].reached = true, Changed = true;
}

static void enter_fn(u32 g, const Ins *i, Set *out, bool known) {
  const Sig *s = M->sig.p + M->fn.p[g].sig;
  reach(g);
  for (u32 k = 0; k < i->nlist; k++) {
    const Set *a = Fx[Fi].val + F->pool.p[i->list + k];
    if (k >= s->narg) { escape(a); continue; }
    if (s->arg[k].agg) {
      if (!Fx[g].par[k].n) set_add(Fx[g].par + k, new_ob(OB_PARAM, g, k, M->ct.p[s->arg[k].ct].size), 0);
      copy_cells(Fx[g].par + k, a, M->ct.p[s->arg[k].ct].size);
    } else if (known) set_or(Fx[g].par + k, a);
  }
  if (s->ret.agg && i->c) {
    Set r = {0};
    bool keep = Changed;
    if (Fx[g].result) set_add(&r, Fx[g].result, 0);
    Changed = keep;
    copy_cells(Fx[Fi].val + i->c, &r, M->ct.p[s->ret.ct].size), free(r.p);
  } else if (i->ty) set_or(out, &Fx[g].ret);
}

static void flow_out(const Ins *i, Set *out) {
  for (u32 k = 0; k < i->nlist; k++) escape(Fx[Fi].val + F->pool.p[i->list + k]);
  if (i->a) escape(Fx[Fi].val + i->a);
  if (i->c) {
    const Set *c = Fx[Fi].val + i->c;
    for (u32 k = 0; k < c->n; k++) if (set_ob(c->p[k])) mark(set_ob(c->p[k]), OF_OPEN);
  }
  if (i->ty >= T_I64 && i->ty != T_F32 && i->ty != T_F64) set_add(out, 0, 0);
}

static void call_back(u32 k, u32 arg) {
  const Set *s = Fx[Fi].val + k;
  for (u32 j = 0; j < s->n; j++) {
    const Obj *o = Ob.p + set_ob(s->p[j]);
    if (o->kind != OB_FUNC) { escape(Fx[Fi].val + arg); continue; }
    u32 g = o->fn;
    reach(g);
    if (M->sig.p[M->fn.p[g].sig].narg) set_or(Fx[g].par, Fx[Fi].val + arg);
    escape(&Fx[g].ret);
  }
}

static void flow_extern(u32 v, Set *out) {
  const Ins *i = F->ins.p + v;
  const char *name = callee_name(i), *spec;
  Set *val = Fx[Fi].val;
  if (SPEC(Makers, name)) {
    bool map = !strcmp(name, "mmap");
    if (map && !fresh_map(F, i)) { set_add(out, 0, 0); return; }
    u32 o = site(v, OB_HEAP, 0);
    set_add(out, o, 0);
    if (!strcmp(name, "realloc")) copy_cells(out, val + arg_of(F, i, 0), ~0ull >> 2);
    return;
  }
  if ((spec = SPEC(Movers, name))) {
    if (strstr(name, "cpy") || strstr(name, "move")) {
      u64 n;
      if (*spec != '2' || !const_of(F, arg_of(F, i, 2), &n)) n = ~0ull >> 2;
      copy_cells(val + arg_of(F, i, 0), val + arg_of(F, i, 1), n);
    }
    if (i->ty) set_or(out, val + arg_of(F, i, 0));
    return;
  }
  if (!(spec = SPEC(Exts, name))) { flow_out(i, out); return; }
  for (u32 k = 0; k < i->nlist; k++) {
    u32 a = F->pool.p[i->list + k];
    Region r = arg_region(F, Fi, i, spec, k);
    if (r.kind == 'e') escape(val + a);
    if (r.kind == 'c') call_back(a, arg_of(F, i, r.a));
    if (r.kind == 'r')
      for (u32 j = 0; j < val[a].n; j++) copy_pair(0, 0, set_ob(val[a].p[j]), set_off(val[a].p[j]), region_size(F, i, r));
    if (r.kind == 'w')
      for (u32 j = 0; j < val[a].n; j++) if (set_ob(val[a].p[j])) mark(set_ob(val[a].p[j]), OF_OPEN);
    if (r.kind == 'p') {
      Set s = {0};
      bool keep = Changed;
      set_smear(&s, val + arg_of(F, i, 0), true), Changed = keep;
      for (u32 j = 0; j < val[a].n; j++) write_cells(set_ob(val[a].p[j]), set_off(val[a].p[j]), 8, &s, true);
      free(s.p);
    }
  }
  spec = strchr(spec, '>');
  if (!i->ty) return;
  if (spec[1] == 'u') set_add(out, 0, 0);
  if (spec[1] == 'i') set_smear(out, val + arg_of(F, i, (u32)spec[2] - '0'), true);
  if (spec[1] == '=') set_or(out, val + arg_of(F, i, (u32)spec[2] - '0'));
}

static bool small_mask(u32 v) {
  u64 x;
  return const_of(F, v, &x) && x < 4096;
}

static u32 base_of(const Fn *f, u32 v, i64 *off) {
  u64 c;
  for (*off = 0; f->ins.p[v].op == OP_PADD && const_of(f, f->ins.p[v].b, &c); v = f->ins.p[v].a) *off += (i64)c;
  return v;
}

static bool quiet(const Fn *f, u32 b, u32 x, u32 y, bool stores) {
  const VecU *l = &f->blk.p[b].ins;
  u32 seen = 0;
  for (u32 k = 0; k < l->n && seen < 2; k++) {
    u8 op = f->ins.p[l->p[k]].op;
    if (l->p[k] == x || l->p[k] == y) seen++;
    else if (seen && (op == OP_CALL || op == OP_ICALL || op == OP_NATIVE || op == OP_MCOPY || op == OP_MSET || (stores && op == OP_STORE)))
      return false;
  }
  return seen == 2;
}

static u32 block_of(const Fn *f, u32 v) {
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) if (f->blk.p[b].ins.p[k] == v) return b;
  return 0;
}

static u32 partner(u32 k, i64 delta, u32 w) {
  const Spot *p = Puts.p + k;
  const Fn *f = M->fn.p + p->fn;
  i64 off, to;
  u32 base = base_of(f, f->ins.p[p->ins].a, &off);
  for (u32 j = k; j && Puts.p[j - 1].fn == p->fn && Puts.p[j - 1].block == p->block;) k = --j;
  for (; k < Puts.n && Puts.p[k].fn == p->fn && Puts.p[k].block == p->block; k++) {
    const Ins *i = f->ins.p + Puts.p[k].ins;
    if (Puts.p + k != p && base_of(f, i->a, &to) == base && to == off + delta && ty_size(M, f->ins.p + i->b) == w &&
        quiet(f, p->block, p->ins, Puts.p[k].ins, false)) return k;
  }
  return NONE;
}

static bool meets(const Set *a, const Set *b) {
  for (u32 i = 0; i < a->n; i++)
    for (u32 j = 0; j < b->n; j++) {
      u32 o = set_ob(a->p[i]);
      i32 x = set_off(a->p[i]), y = set_off(b->p[j]);
      if (o == set_ob(b->p[j]) && (x == ANY || y == ANY || cell_at(o, x) == cell_at(o, y) || x & 7 || y & 7)) return true;
    }
  return false;
}

static void relate(u32 fn, u32 t, u32 a, u32 pos, u32 depth);

static bool relate_cells(u32 fn, u32 t, u32 a, u32 pos, u32 depth) {
  const Fn *f = M->fn.p + fn;
  const Ins *x = f->ins.p + t, *y = f->ins.p + a;
  const Set *s = Fx[fn].val + x->a, *r = Fx[fn].val + y->a;
  i64 from, to;
  u32 w = ty_size(M, y);
  if (base_of(f, x->a, &from) != base_of(f, y->a, &to) || ty_size(M, x) != 8) return false;
  if (!quiet(f, block_of(f, t), t, a, true)) return false;
  for (u32 k = 0; k < s->n; k++) if (Ob.p[set_ob(s->p[k])].flags & (OF_ESCAPED | OF_OPEN | OF_BLUR)) return false;
  for (u32 k = 0; k < r->n; k++) if (Ob.p[set_ob(r->p[k])].flags & (OF_ESCAPED | OF_OPEN | OF_BLUR)) return false;
  for (u32 go = 0; go < 2; go++)
    for (u32 k = 0; k < Puts.n; k++) {
      const Spot *p = Puts.p + k;
      if (!Fx[p->fn].reached) continue;
      const Ins *i = M->fn.p[p->fn].ins.p + p->ins;
      const Set *at = Fx[p->fn].val + i->a;
      if (!Fx[p->fn].val[i->b].n) continue;
      bool first = meets(at, s), second = meets(at, r);
      if (go) { if (first) relate(p->fn, i->b, M->fn.p[p->fn].ins.p[Puts.p[partner(k, to - from, w)].ins].b, pos, depth); continue; }
      if (first && (second || ty_size(M, M->fn.p[p->fn].ins.p + i->b) != 8 || partner(k, to - from, w) == NONE)) return false;
      if (!second) continue;
      u32 q = partner(k, from - to, 8);
      if (q == NONE || !Fx[p->fn].val[M->fn.p[p->fn].ins.p[Puts.p[q].ins].b].n) return false;
    }
  return true;
}

static void relate(u32 fn, u32 t, u32 a, u32 pos, u32 depth) {
  const Fn *f = M->fn.p + fn;
  const Ins *x = f->ins.p + t, *y = f->ins.p + a;
  u32 taken = f->sym < Sym_ob.n ? Sym_ob.p[f->sym] : NONE;
  if (depth < 6 && x->op == OP_PARAM && y->op == OP_PARAM && M->sym.p[f->sym].flags & SYM_PRIVATE && taken == NONE) {
    for (u32 k = 0; k < Calls.n; k++) {
      const Fn *g = M->fn.p + Calls.p[k].fn;
      const Ins *i = g->ins.p + Calls.p[k].ins;
      if (Fx[Calls.p[k].fn].reached && M->sym.p[i->sym].fn == fn)
        relate(Calls.p[k].fn, arg_of(g, i, (u32)x->imm), arg_of(g, i, (u32)y->imm), pos, depth + 1);
    }
    return;
  }
  if (depth < 6 && x->op == OP_LOAD && y->op == OP_LOAD && relate_cells(fn, t, a, pos, depth + 1)) return;
  const Set *s = Fx[fn].val + t, *v = Fx[fn].val + a;
  for (u32 k = 0; k < s->n; k++) {
    if (Ob.p[set_ob(s->p[k])].kind != OB_FUNC) { escape(v); continue; }
    u32 g = Ob.p[set_ob(s->p[k])].fn;
    const Sig *q = M->sig.p + M->fn.p[g].sig;
    if (pos >= q->narg) escape(v);
    else if (!q->arg[pos].agg) set_or(Fx[g].par + pos, v);
  }
}

static void flow(u32 v) {
  const Ins *i = F->ins.p + v;
  Info *x = Fx + Fi;
  Set *val = x->val, *out = val + v;
  u64 c;
  switch (i->op) {
  case OP_ADDR: set_add(out, sym_ob(i->sym), (i64)i->imm); break;
  case OP_SLOT: set_add(out, site(v, OB_SLOT, i->imm), 0); break;
  case OP_PARAM: set_or(out, x->par + i->imm); break;
  case OP_PHI: for (u32 k = 1; k < i->nlist; k += 2) set_or(out, val + F->pool.p[i->list + k]); break;
  case OP_COPY: case OP_P2I: case OP_I2P: case OP_ZEXT: case OP_SEXT: set_or(out, val + i->a); break;
  case OP_BITCAST: set_smear(out, val + i->a, true); break;
  case OP_TRUNC: set_smear(out, val + i->a, false); break;
  case OP_SELECT: set_or(out, val + i->b), set_or(out, val + i->c); break;
  case OP_PADD:
    if (const_of(F, i->a, &c)) set_shift(out, val + i->b, (Cong){0, c}, 1);
    else set_shift(out, val + i->a, x->cong[i->b], 1), expose(val + i->b);
    break;
  case OP_ADD:
    if (i->ty != T_I64) { set_smear(out, val + i->a, false), set_smear(out, val + i->b, false); break; }
    set_shift(out, val + i->a, x->cong[i->b], 1), set_shift(out, val + i->b, x->cong[i->a], 1);
    break;
  case OP_SUB:
    if (i->ty != T_I64) { set_smear(out, val + i->a, false), set_smear(out, val + i->b, false); break; }
    if (Late == 1 && !val[i->b].n) set_shift(out, val + i->a, x->cong[i->b], -1);
    expose(val + i->a), expose(val + i->b);
    if (Late == 2 && !same_home(val + i->a, val + i->b)) set_smear(out, val + i->a, true), set_smear(out, val + i->b, true);
    break;
  case OP_AND:
    if (small_mask(i->a) || small_mask(i->b)) { expose(val + i->a), expose(val + i->b); break; }
    set_smear(out, val + i->a, true), set_smear(out, val + i->b, true);
    break;
  case OP_OR: case OP_XOR: case OP_SHL: case OP_LSHR: case OP_ASHR: case OP_MUL: case OP_UDIV: case OP_SDIV: case OP_NEG: case OP_NOT:
    set_smear(out, val + i->a, true);
    if (i->b) set_smear(out, val + i->b, true);
    break;
  case OP_UREM: case OP_SREM: expose(val + i->a), expose(val + i->b); break;
  case OP_S2F: case OP_U2F: expose(val + i->a); break;
  case OP_LOAD: {
    u32 w = ty_size(M, i);
    for (u32 k = 0; k < val[i->a].n; k++) read_cells(set_ob(val[i->a].p[k]), set_off(val[i->a].p[k]), MAX(w, 1), out, w >= 8);
    break;
  }
  case OP_STORE: {
    u32 w = ty_size(M, F->ins.p + i->b);
    Exact = true;
    for (u32 k = 0; k < val[i->a].n; k++) write_cells(set_ob(val[i->a].p[k]), set_off(val[i->a].p[k]), MAX(w, 1), val + i->b, w >= 8);
    Exact = false;
    break;
  }
  case OP_MCOPY: copy_cells(val + i->a, val + i->b, i->imm); break;
  case OP_NATIVE: {
    Weave w;
    if (i->flags & IF_PURE) { for (u32 k = 0; k < i->nlist; k++) set_smear(out, val + F->pool.p[i->list + k], true); break; }
    if (weave_op(F, i, &w)) {
      const Set *a = val + w.addr;
      for (u32 k = 0; k < a->n; k++) {
        if (w.store) write_cells(set_ob(a->p[k]), set_off(a->p[k]), w.bytes, val + w.value, true);
        else read_cells(set_ob(a->p[k]), set_off(a->p[k]), w.bytes, out, true);
      }
      if (w.value && !w.store) set_or(out, val + w.value);
      break;
    }
    flow_out(i, out);
    break;
  }
  case OP_CALL: {
    const Sym *y = M->sym.p + i->sym;
    if (y->fn != NONE && M->fn.p[y->fn].blk.n) enter_fn(y->fn, i, out, true);
    else flow_extern(v, out);
    break;
  }
  case OP_ICALL: {
    bool loose = false;
    for (u32 k = 0; k < val[i->a].n; k++) {
      const Obj *o = Ob.p + set_ob(val[i->a].p[k]);
      if (o->kind == OB_FUNC) enter_fn(o->fn, i, out, false);
      else loose = true;
    }
    for (u32 k = 0; k < i->nlist; k++) if (val[F->pool.p[i->list + k]].n) relate(Fi, i->a, F->pool.p[i->list + k], k, 0);
    if (loose) flow_out(i, out);
    break;
  }
  case OP_RET:
    if (!i->a) break;
    if (M->sig.p[F->sig].ret.agg) {
      if (!x->result) x->result = new_ob(OB_RESULT, Fi, 0, M->ct.p[M->sig.p[F->sig].ret.ct].size), Changed = true;
      Set r = {0};
      bool keep = Changed;
      set_add(&r, x->result, 0), Changed = keep;
      copy_cells(&r, val + i->a, M->ct.p[M->sig.p[F->sig].ret.ct].size), free(r.p);
    } else set_or(&x->ret, val + i->a);
    break;
  default: break;
  }
}

static bool open_fn(const Fn *f) { return !(M->sym.p[f->sym].flags & SYM_PRIVATE); }

static void leak(void) {
  for (u32 o = 1; o < Ob.n; o++) {
    if (!(Ob.p[o].flags & OF_ESCAPED)) continue;
    if (Ob.p[o].kind == OB_FUNC) {
      u32 g = Ob.p[o].fn;
      reach(g), escape(&Fx[g].ret);
      for (u32 k = 0; k < M->sig.p[M->fn.p[g].sig].narg; k++) set_add(Fx[g].par + k, 0, 0);
      if (Fx[g].result) mark(Fx[g].result, OF_ESCAPED);
    }
    for (u32 k = 0; k < Ob.p[o].cell.n; k++) escape(&Ob.p[o].cell.p[k].s);
  }
}

static void solve(void) {
  for (Late = 0; Late < 3;) {
    Changed = false;
    for (Fi = 0; Fi < M->fn.n; Fi++) {
      if (!Fx[Fi].reached) continue;
      F = M->fn.p + Fi;
      for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) flow(F->blk.p[b].ins.p[k]);
    }
    leak(), renew();
    Late = Changed ? 0 : Late + 1;
  }
}

static u32 cls(u32 o) {
  while (Ob.p[o].up != o) o = Ob.p[o].up = Ob.p[Ob.p[o].up].up;
  return o;
}
static void unify(u32 a, u32 b) {
  a = cls(a), b = cls(b);
  if (a == b) return;
  if (a > b) { u32 t = a; a = b, b = t; }
  Ob.p[b].up = a, Ob.p[a].flags |= Ob.p[b].flags & (OF_PLAIN | OF_WEAVE | OF_KEEP), Ob.p[a].heat += Ob.p[b].heat;
}

static Align align_of(u32 fn, u32 v) {
  const Set *s = Fx[fn].val + v;
  Align a = {0, 0};
  for (u32 k = 0; k < s->n; k++) {
    u32 o = set_ob(s->p[k]), g = (u32)gcd(Ob.p[o].mod, 8), r;
    if (set_off(s->p[k]) == ANY) g = 1;
    r = (u32)set_off(s->p[k]) & (g - 1);
    if (!k) { a = (Align){g, r}; continue; }
    a.g = MIN(a.g, g);
    while ((a.r ^ r) & (a.g - 1)) a.g /= 2;
    a.r &= a.g - 1;
  }
  return s->n ? a : (Align){1, 0};
}


static bool Loose;
static double Total;

static void access(u32 v, double heat) {
  const Set *s = Fx[Fi].val + v;
  u64 c;
  if (!s->n) { Loose |= !const_of(F, v, &c); return; }
  for (u32 k = 1; k < s->n; k++) unify(set_ob(s->p[0]), set_ob(s->p[k]));
  Obj *o = Ob.p + cls(set_ob(s->p[0]));
  o->heat += heat;
  if (F->level == L_MAX) o->flags |= OF_KEEP;
}

static void group(void) {
  Loose = false;
  for (u32 o = 0; o < Ob.n; o++) {
    Obj *b = Ob.p + o;
    b->up = o, b->heat = 0, b->flags &= (u8)~(OF_PLAIN | OF_WEAVE | OF_KEEP);
    if (b->kind == OB_FOREIGN || b->kind == OB_FUNC || b->kind == OB_RESULT || b->flags & OF_ESCAPED) b->flags |= OF_PLAIN;
    if (b->kind != OB_DATA) continue;
    const Sym *y = M->sym.p + b->ref;
    bool image = y->kind == SYM_STR ? y->bytes != NULL : (y->flags & (SYM_IMAGE | SYM_RELOC)) && y->bytes;
    if (!image || y->kind == SYM_TLS || y->size > DATA_LIMIT) b->flags |= OF_PLAIN;
  }
  for (Fi = 0; Fi < M->fn.n; Fi++) {
    if (!Fx[Fi].reached) continue;
    F = M->fn.p + Fi;
    for (u32 b = 0; b < F->blk.n; b++) {
      double w = MAX((double)F->blk.p[b].freq, 1e-9);
      for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
        const Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
        Weave e;
        if (i->op == OP_LOAD || i->op == OP_STORE || i->op == OP_MSET) access(i->a, w);
        else if (i->op == OP_MCOPY) access(i->a, w), access(i->b, w);
        else if (i->op == OP_NATIVE && weave_op(F, i, &e)) {
          access(e.addr, w * 4);
          const Set *s = Fx[Fi].val + e.addr;
          Align a = align_of(Fi, e.addr);
          if (s->n) Ob.p[cls(set_ob(s->p[0]))].flags |= OF_WEAVE | (a.g < 4 || a.r & 3 ? OF_PLAIN : 0);
        } else if (i->op == OP_CALL || i->op == OP_ICALL) {
          const Sig *g = M->sig.p + i->sig;
          const char *name = callee_name(i), *spec = SPEC(Exts, name);
          bool mover = SPEC(Movers, name) || SPEC(Makers, name);
          for (u32 j = 0; j < i->nlist; j++) {
            u32 a = F->pool.p[i->list + j];
            if (j < g->narg && g->arg[j].agg) access(a, w);
            else if (mover && F->ins.p[a].ty == T_PTR && Fx[Fi].val[a].n) access(a, w);
            else if (spec) {
              Region r = arg_region(F, Fi, i, spec, j);
              if (r.kind != '.' && r.kind != 'c' && r.kind != 'e' && Fx[Fi].val[a].n) access(a, w);
            }
          }
          if (g->ret.agg && i->c) access(i->c, w);
          if (name && !strcmp(name, "realloc") && Fx[Fi].val[arg_of(F, i, 0)].n)
            unify(set_ob(Fx[Fi].val[arg_of(F, i, 0)].p[0]), Fx[Fi].site[F->blk.p[b].ins.p[k]]);
        } else if (i->op == OP_RET && i->a && M->sig.p[F->sig].ret.agg) access(i->a, w);
      }
    }
  }
}

static void pin(void) {
  for (bool again = true; again;) {
    again = false;
    for (u32 o = 0; o < Ob.n; o++) {
      if (Ob.p[o].kind != OB_DATA || (Ob.p[cls(o)].form && !(Ob.p[cls(o)].flags & OF_PLAIN))) continue;
      const Sym *y = M->sym.p + Ob.p[o].ref;
      for (u32 k = 0; k < y->nrel; k++) {
        Obj *t = Ob.p + cls(sym_ob(y->rel[k].sym));
        if (!(t->flags & OF_PLAIN) || t->form) t->flags |= OF_PLAIN, t->form = PLAIN, again = true;
      }
    }
  }
}

static bool uncover(void) {
  bool any = false;
  if (Loose) for (u32 o = 1; o < Ob.n; o++)
    if (Ob.p[o].flags & OF_EXPOSED && !(Ob.p[o].flags & OF_ESCAPED)) Ob.p[o].flags |= OF_ESCAPED, any = true;
  return any;
}

static void analyse(void) {
  Fx = zalloc(M->fn.n * sizeof *Fx), Ob.n = 0, Sym_ob.n = 0;
  new_ob(OB_FOREIGN, NONE, 0, 0);
  Ob.p[0].flags = OF_ESCAPED | OF_OPEN;
  for (Fi = 0; Fi < M->fn.n; Fi++) {
    F = M->fn.p + Fi;
    const Sig *s = M->sig.p + F->sig;
    Info *x = Fx + Fi;
    x->nval = F->ins.n, x->val = zalloc((F->ins.n + 1) * sizeof *x->val), x->site = zalloc((F->ins.n + 1) * sizeof *x->site);
    x->par = zalloc((s->narg + 1) * sizeof *x->par);
    find_congs();
    if (!F->blk.n || F->flags & FN_GONE || !open_fn(F)) continue;
    x->reached = true;
    for (u32 k = 0; k < s->narg; k++) {
      if (s->arg[k].agg) set_add(x->par + k, new_ob(OB_PARAM, Fi, k, M->ct.p[s->arg[k].ct].size), 0), mark(Ob.n - 1, OF_OPEN);
      else set_add(x->par + k, 0, 0);
    }
    if (F->sym < M->sym.n) mark(sym_ob(F->sym), OF_ESCAPED);
  }
  Puts.n = Calls.n = 0;
  for (Fi = 0; Fi < M->fn.n; Fi++)
    for (u32 b = 0; b < M->fn.p[Fi].blk.n; b++)
      for (u32 k = 0; k < M->fn.p[Fi].blk.p[b].ins.n; k++) {
        Spot p = {Fi, b, M->fn.p[Fi].blk.p[b].ins.p[k]};
        const Ins *i = M->fn.p[Fi].ins.p + p.ins;
        if (i->op == OP_STORE) vpush(Puts, p);
        else if (i->op == OP_CALL && M->sym.p[i->sym].fn != NONE) vpush(Calls, p);
      }
  Total = whole_graph(M)->total;
  do solve(), group(); while (uncover());
}

static int by_heat(const void *a, const void *b) {
  double x = Ob.p[*(const u32 *)a].heat, y = Ob.p[*(const u32 *)b].heat;
  return x < y ? -1 : x > y ? 1 : *(const u32 *)a < *(const u32 *)b ? -1 : 1;
}

static void choose(void) {
  static const double strong[] = {0, 0.01, 0.03, 0.10}, light[] = {0, 0.04, 0.12, 1e30};
  double mix = Total * strong[M->opt.level], lin = Total * light[M->opt.level];
  VecU l = {0};
  for (u32 o = 0; o < Ob.n; o++) {
    Obj *b = Ob.p + o;
    b->form = PLAIN;
    if (cls(o) != o || b->flags & OF_PLAIN || b->heat <= 0) continue;
    b->salt[0] = rng(&R), b->salt[1] = rng(&R) | 1;
    vpush(l, o);
  }
  if (l.n) qsort(l.p, l.n, sizeof *l.p, by_heat);
  for (u32 k = 0; k < l.n; k++) {
    Obj *b = Ob.p + l.p[k];
    if (!(b->flags & OF_WEAVE) && (mix -= b->heat * 7) >= 0) b->form = MIX;
    else if ((lin -= b->heat * 2.5) >= 0 || b->flags & OF_KEEP) b->form = LIN;
  }
  free(l.p), pin();
}

typedef struct { u32 cls, form, m, k1, k2, hi, ka, kb; } Key;
typedef struct { u32 cls, text, value; const char *shape; u32 from; } Memo;
enum { H_COPY, H_SET, H_REKEY, H_STR, H_IN, H_OUT, H_DROP, H_GROW, H_DUP, H_SCPY, H_SCAT, H_PUT, H_INIT };
typedef struct { u8 kind, from, to; u32 sym; } Helper;
typedef struct { u32 size, ct; const char *word, *wide; } Vect;

static Vec(Helper) Help;
static Vec(Vect) Vects;
static Vec(Key *) Keys;
static Vec(Memo) Memos;
static VecU *Out, *After, *Front, Start, Heads, Moved_to, Moved_at;
static Vec(Memo) Elems;
static u32 Cur, *Shadow, *Wide, Nold, Sess, *Home;
static u64 Mix1, Mix2;
static const char *Cell_name, *Lock_name;
static u32 Encoded, Touched, Plainly;

static u32 emit(Ins i) {
  if (!Out) return ir_add(F, Cur, i);
  u32 v = ir_new(F, i);
  vpush(*Out, v);
  return v;
}
static u32 num(u8 ty, u64 x) { return emit((Ins){.op = OP_CONST, .ty = ty, .imm = x}); }
static u32 op1(u8 op, u8 ty, u32 a) { return emit((Ins){.op = op, .ty = ty, .a = a}); }
static u32 op2(u8 op, u8 ty, u32 a, u32 b) { return emit((Ins){.op = op, .ty = ty, .a = a, .b = b}); }
static u32 opk(u8 op, u8 ty, u32 a, u64 k) { return op2(op, ty, a, num(op >= OP_EQ && op <= OP_SLE ? F->ins.p[a].ty : ty, k)); }
static u32 at(u32 p, u64 off) { return off ? op2(OP_PADD, T_PTR, p, num(T_I64, off)) : p; }
static u32 text(u8 ty, u32 ct, u16 flags, const char *s, const u32 *v, u32 n) {
  return emit((Ins){.op = OP_NATIVE, .ty = ty, .ct = ct, .flags = flags, .text = s, .list = ir_list(F, v, n), .nlist = n});
}

static u32 base_ct(u8 ty) {
  static const Ctype base[] = {{"void", 0, 1}, {"unsigned char", 1, 1}, {"unsigned short", 2, 2}, {"unsigned", 4, 4},
    {"unsigned long", 8, 8}, {"unsigned __int128", 16, 16}, {"float", 4, 4}, {"double", 8, 8}, {"char *", 8, 8}};
  for (u32 k = 0; k < M->ct.n; k++) if (!strcmp(M->ct.p[k].name, base[ty].name)) return k;
  vpush(M->ct, base[ty]);
  return M->ct.n - 1;
}

static const Vect *vect(u32 size) {
  for (u32 k = 0; k < Vects.n; k++) if (Vects.p[k].size == size) return Vects.p + k;
  Vect v = {size, M->ct.n, hard_ident(M), hard_ident(M)};
  bprintf(&M->head, "typedef unsigned %s __attribute__((vector_size(%u)));\ntypedef unsigned long %s __attribute__((vector_size(%u)));\n",
          v.word, size, v.wide, size);
  vpush(M->ct, ((Ctype){v.word, size, size})), vpush(Vects, v);
  return Vects.p + Vects.n - 1;
}

static const char *keep_text(const char *s) {
  static Vec(const char *) all;
  for (u32 k = 0; k < all.n; k++) if (!strcmp(all.p[k], s)) return all.p[k];
  vpush(all, s);
  return s;
}

static u32 blend(u32 h, u32 ka, u32 kb) {
  u32 t = op2(OP_MUL, T_I64, op2(OP_ADD, T_I64, h, ka), kb);
  t = op2(OP_XOR, T_I64, t, opk(OP_LSHR, T_I64, t, 32));
  t = opk(OP_MUL, T_I64, t, Mix2);
  return op2(OP_XOR, T_I64, t, opk(OP_LSHR, T_I64, t, 29));
}
static u64 blend_now(u64 h, u64 ka) {
  u64 t = (h + ka) * (ka * Mix1 | 1);
  t = (t ^ t >> 32) * Mix2;
  return t ^ t >> 29;
}

static Key key_open(u32 form, u32 m) {
  Key k = {.form = form, .m = m};
  if (form == LIN) {
    k.k1 = op1(OP_TRUNC, T_I32, m), k.k2 = op1(OP_TRUNC, T_I32, opk(OP_LSHR, T_I64, m, 32));
    k.hi = opk(OP_SHL, T_I64, m, 32);
  } else k.ka = m, k.kb = opk(OP_OR, T_I64, opk(OP_MUL, T_I64, m, Mix1), 1);
  return k;
}

static u32 key_mix(u32 c) {
  const Obj *o = Ob.p + c;
  u32 t = opk(OP_MUL, T_I64, opk(OP_XOR, T_I64, Sess, o->salt[0]), o->salt[1]);
  t = opk(OP_MUL, T_I64, op2(OP_XOR, T_I64, t, opk(OP_LSHR, T_I64, t, 31)), Mix2);
  t = op2(OP_XOR, T_I64, t, opk(OP_LSHR, T_I64, t, 30));
  return o->form == LIN ? opk(OP_OR, T_I64, t, 1) : t;
}

static Key *key_of(u32 c) {
  for (u32 k = 0; k < Keys.n; k++) if (Keys.p[k]->cls == c) return Keys.p[k];
  VecU *was = Out;
  if (After) Out = &Start;
  Key *k = xalloc(NULL, sizeof *k);
  *k = key_open(Ob.p[c].form, key_mix(c)), k->cls = c;
  Out = was, vpush(Keys, k);
  return k;
}

static Key *key_at(u32 v) {
  if (v >= Nold || !Fx[Fi].val[v].n) return NULL;
  u32 c = cls(set_ob(Fx[Fi].val[v].p[0]));
  return Ob.p[c].form ? key_of(c) : NULL;
}

static u32 memo(const Key *k, u32 what, const char *shape) {
  for (u32 j = 0; After && j < Memos.n; j++) if (Memos.p[j].cls == k->cls && Memos.p[j].text == what && Memos.p[j].shape == shape) return Memos.p[j].value;
  VecU *was = Out;
  if (After) Out = &Start;
  u32 v = shape ? text(T_NAT, what, IF_PURE, shape, &k->k1, 1) : opk(OP_MUL, T_I32, k->k1, what);
  Out = was, vpush(Memos, ((Memo){k->cls, what, v, shape, 0}));
  return v;
}

static u32 line(const Key *k, u32 p) {
  u32 g = op1(OP_TRUNC, T_I32, opk(OP_LSHR, T_I64, op1(OP_P2I, T_I64, p), 2));
  return op2(OP_ADD, T_I32, op2(OP_MUL, T_I32, g, k->k1), k->k2);
}

static u32 narrow(u32 x) {
  const Ins *i = F->ins.p + x;
  if ((i->op == OP_ZEXT || i->op == OP_SEXT) && F->ins.p[i->a].ty == T_I32) return i->a;
  return op1(OP_TRUNC, T_I32, x);
}

static bool loops_back(u32 v) {
  const Ins *i = F->ins.p + v;
  for (u32 k = 1; k < i->nlist; k += 2) {
    u32 x = F->pool.p[i->list + k];
    for (u32 n = 0; n < 8 && F->ins.p[x].op == OP_PADD; n++) x = F->ins.p[x].a;
    if (x == v && F->pool.p[i->list + k] != v) return true;
  }
  return false;
}

static u32 shadow(const Key *k, u32 v) {
  if (!After || v >= Nold) return line(k, v);
  if (Shadow[v]) return Shadow[v];
  VecU *was = Out;
  Ins i = F->ins.p[v];
  Out = After + v;
  if (i.op == OP_PHI && loops_back(v)) {
    u32 s = Shadow[v] = ir_new(F, (Ins){.op = OP_PHI, .ty = T_I32});
    VecU l = {0};
    vpush(Front[Home[v]], s);
    for (u32 j = 0; j < i.nlist; j += 2) {
      u32 x = shadow(k, F->pool.p[i.list + j + 1]);
      vpush(l, F->pool.p[i.list + j]), vpush(l, x);
    }
    F->ins.p[s].list = ir_list(F, l.p, l.n), F->ins.p[s].nlist = l.n, free(l.p);
    return Out = was, s;
  }
  u32 s = 0;
  Cong c = i.op == OP_PADD ? Fx[Fi].cong[i.b] : (Cong){1, 0};
  if (i.op == OP_PADD && !(c.d % 4) && !(c.r % 4)) {
    u32 base = shadow(k, i.a), step;
    Ins b = F->ins.p[i.b];
    u64 x;
    Out = After + v;
    if (!c.d) step = memo(k, (u32)((i64)c.r / 4), NULL);
    else if (b.op == OP_SHL && const_of(F, b.b, &x) && x >= 2 && x < 34) step = op2(OP_MUL, T_I32, narrow(b.a), memo(k, 1u << (x - 2), NULL));
    else if (b.op == OP_MUL && const_of(F, b.b, &x) && !(x % 4)) step = op2(OP_MUL, T_I32, narrow(b.a), memo(k, (u32)(x / 4), NULL));
    else step = op2(OP_MUL, T_I32, op1(OP_TRUNC, T_I32, opk(OP_LSHR, T_I64, i.b, 2)), k->k1);
    s = op2(OP_ADD, T_I32, base, step);
  } else s = line(k, v);
  return Out = was, Shadow[v] = s;
}

static u32 spread(const Vect *t, u32 x) {
  return text(T_NAT, t->ct, IF_PURE, keep_text(xfmt("$0 + (%s){0}", t->word)), &x, 1);
}
static u32 sum(const Vect *t, u32 a, u32 b) { return text(T_NAT, t->ct, IF_PURE, "$0 + $1", (u32[]){a, b}, 2); }

static bool turns(u32 v) {
  const Ins *i = F->ins.p + v;
  for (u32 k = 1; k < i->nlist; k += 2) {
    u32 x = F->pool.p[i->list + k];
    for (u32 n = 0; n < 8 && x != v && F->ins.p[x].op == OP_ADD; n++) x = F->ins.p[x].a;
    if (x == v && F->pool.p[i->list + k] != v) return true;
  }
  return false;
}

static u32 lift(const Key *k, const Vect *t, u32 x, u32 scale) {
  if (F->ins.p[x].op == OP_ZEXT && F->ins.p[F->ins.p[x].a].ty == T_I32) x = F->ins.p[x].a;
  for (u32 j = 0; j < Elems.n; j++)
    if (Elems.p[j].cls == k->cls && Elems.p[j].text == scale && !Elems.p[j].shape && Elems.p[j].from == x) return Elems.p[j].value;
  VecU *was = Out;
  Ins i = F->ins.p[x];
  u32 v;
  Out = i.op == OP_CONST ? &Start : After + x;
  if (i.op == OP_PHI && turns(x)) {
    v = ir_new(F, (Ins){.op = OP_PHI, .ty = T_NAT, .ct = t->ct});
    vpush(Elems, ((Memo){k->cls, scale, v, NULL, x}));
    VecU l = {0};
    vpush(Front[Home[x]], v);
    for (u32 j = 0; j < i.nlist; j += 2) {
      u32 y = lift(k, t, F->pool.p[i.list + j + 1], scale);
      vpush(l, F->pool.p[i.list + j]), vpush(l, y);
    }
    F->ins.p[v].list = ir_list(F, l.p, l.n), F->ins.p[v].nlist = l.n, free(l.p);
    return Out = was, v;
  }
  bool rides = false;
  for (u32 j = i.a, n = 0; i.op == OP_ADD && n < 8 && !rides; n++) {
    rides = F->ins.p[j].op == OP_PHI && turns(j);
    if (F->ins.p[j].op != OP_ADD) break;
    j = F->ins.p[j].a;
  }
  if (i.op == OP_CONST) v = spread(t, opk(OP_MUL, T_I32, k->k1, (u32)i.imm * scale));
  else if (rides) {
    u32 a = lift(k, t, i.a, scale), b = lift(k, t, i.b, scale);
    Out = After + x, v = sum(t, a, b);
  } else v = spread(t, op2(OP_MUL, T_I32, i.ty == T_I32 ? x : op1(OP_TRUNC, T_I32, x), memo(k, scale, NULL)));
  vpush(Elems, ((Memo){k->cls, scale, v, NULL, x}));
  return Out = was, v;
}

static u32 lanes_of(const Key *k, const Vect *t) {
  Buf b = {0};
  bprintf(&b, "$0 * (%s){", t->word);
  for (u32 j = 0; j < t->size / 4; j++) bprintf(&b, "%s%u", j ? ", " : "", j);
  bputs(&b, "}");
  return memo(k, t->ct, keep_text(b.p));
}

static u32 wide_shadow(const Key *k, const Vect *t, u32 v) {
  if (v >= Nold) return sum(t, spread(t, line(k, v)), lanes_of(k, t));
  if (Wide[v]) return Wide[v];
  VecU *was = Out;
  Ins i = F->ins.p[v];
  Out = After + v;
  if (i.op == OP_PHI && loops_back(v)) {
    u32 s = Wide[v] = ir_new(F, (Ins){.op = OP_PHI, .ty = T_NAT, .ct = t->ct});
    VecU l = {0};
    vpush(Front[Home[v]], s);
    for (u32 j = 0; j < i.nlist; j += 2) {
      u32 x = wide_shadow(k, t, F->pool.p[i.list + j + 1]);
      vpush(l, F->pool.p[i.list + j]), vpush(l, x);
    }
    F->ins.p[s].list = ir_list(F, l.p, l.n), F->ins.p[s].nlist = l.n, free(l.p);
    return Out = was, s;
  }
  u32 s;
  Cong c = i.op == OP_PADD ? Fx[Fi].cong[i.b] : (Cong){1, 0};
  Ins b = i.op == OP_PADD ? F->ins.p[i.b] : (Ins){0};
  u64 x = 0;
  if (b.op == OP_SHL && const_of(F, b.b, &x)) x = x >= 2 && x < 34 ? 1ull << x : 0;
  else if (b.op == OP_MUL && !const_of(F, b.b, &x)) x = 0;
  if (i.op == OP_PADD && !c.d && !(c.r % 4)) {
    u32 base = wide_shadow(k, t, i.a);
    Out = After + v, s = sum(t, base, spread(t, memo(k, (u32)((i64)c.r / 4), NULL)));
  } else if (i.op == OP_PADD && x && !(x % 4) && b.op != OP_CONST) {
    u32 base = wide_shadow(k, t, i.a), step = lift(k, t, b.a, (u32)(x / 4));
    Out = After + v, s = sum(t, base, step);
  } else {
    u32 one = shadow(k, v);
    Out = After + v, s = sum(t, spread(t, one), lanes_of(k, t));
  }
  return Out = was, Wide[v] = s;
}

static u32 pair(const Key *k, u32 t) {
  t = op1(OP_ZEXT, T_I64, t);
  return op2(OP_ADD, T_I64, op2(OP_OR, T_I64, t, opk(OP_SHL, T_I64, t, 32)), k->hi);
}
static u32 fit(u32 v, u32 w) { return w == 8 ? v : op1(OP_TRUNC, w == 4 ? T_I32 : w == 2 ? T_I16 : T_I8, v); }
static u32 join(u32 lo, u32 hi) {
  return op2(OP_OR, T_I128, op1(OP_ZEXT, T_I128, lo), op2(OP_SHL, T_I128, op1(OP_ZEXT, T_I128, hi), num(T_I128, 64)));
}

static u32 pad(const Key *k, u32 p, Align a, u32 w) {
  u32 unit = k->form == LIN ? 4 : 8, mask = unit - 1;
  bool known = a.g >= unit;
  u32 step = a.r & mask;
  if (k->form == LIN) {
    u32 t = shadow(k, p);
    bool even = known && !step;
    if (even && w == 4) return t;
    if (even && w == 8) return pair(k, t);
    if (w == 16) {
      if (even) return join(pair(k, t), pair(k, op2(OP_ADD, T_I32, t, memo(k, 2, NULL))));
      return join(pad(k, p, a, 8), pad(k, at(p, 8), a, 8));
    }
    bool inside = w == 1 || (w == 2 && a.g >= 2 && !(a.r & 1));
    if (inside) {
      if (known) return fit(step ? opk(OP_LSHR, T_I32, t, 8 * step) : t, w);
      u32 s = opk(OP_SHL, T_I32, opk(OP_AND, T_I32, op1(OP_TRUNC, T_I32, op1(OP_P2I, T_I64, p)), 3), 3);
      return fit(op2(OP_LSHR, T_I32, t, s), w);
    }
    u32 lo = pair(k, t), s = known ? num(T_I64, 8 * step) : opk(OP_SHL, T_I64, opk(OP_AND, T_I64, op1(OP_P2I, T_I64, p), 3), 3);
    lo = op2(OP_LSHR, T_I64, lo, s);
    if (w < 8) return fit(lo, w);
    u32 hi = opk(OP_SHL, T_I64, op1(OP_ZEXT, T_I64, op2(OP_ADD, T_I32, t, memo(k, 2, NULL))), 1);
    return op2(OP_OR, T_I64, lo, op2(OP_SHL, T_I64, hi, op2(OP_SUB, T_I64, num(T_I64, 63), s)));
  }
  if (w == 16) return join(pad(k, p, a, 8), pad(k, at(p, 8), a, 8));
  u32 raw = op1(OP_P2I, T_I64, p), h = opk(OP_LSHR, T_I64, raw, 3), lo = blend(h, k->ka, k->kb);
  if (known && !step) return fit(lo, w);
  u32 s = known ? num(T_I64, 8 * step) : opk(OP_SHL, T_I64, opk(OP_AND, T_I64, raw, 7), 3);
  lo = op2(OP_LSHR, T_I64, lo, s);
  if (w == 1 || (a.g >= w && !(a.r % w)) || (known && step + w <= 8)) return fit(lo, w);
  u32 hi = blend(opk(OP_ADD, T_I64, h, 1), k->ka, k->kb);
  return fit(op2(OP_OR, T_I64, lo, op2(OP_SHL, T_I64, opk(OP_SHL, T_I64, hi, 1), op2(OP_SUB, T_I64, num(T_I64, 63), s))), w);
}

static u32 helper(u8 kind, u32 from, u32 to) {
  static const char *const args[] = {"pplll", "plll", "plll", "pll", "pll", "ppll", "pl", "pll", "pll", "ppll", "ppll", "pll", ""};
  static const char ret[] = "vvvppvvppvvvl";
  for (u32 k = 0; k < Help.n; k++) if (Help.p[k].kind == kind && Help.p[k].from == from && Help.p[k].to == to) return Help.p[k].sym;
  u32 n = (u32)strlen(args[kind]);
  u8 r = ret[kind] == 'v' ? T_VOID : ret[kind] == 'p' ? T_PTR : T_I64;
  Sig s = {.ret = {r, false, base_ct(r)}, .arg = xalloc(NULL, n * sizeof *s.arg), .narg = n};
  for (u32 k = 0; k < n; k++) {
    u8 t = args[kind][k] == 'p' ? T_PTR : T_I64;
    s.arg[k] = (Slot){t, false, base_ct(t)};
  }
  vpush(M->sig, s);
  vpush(M->sym, ((Sym){.kind = SYM_FUNC, .name = hard_ident(M), .sig = M->sig.n - 1, .fn = NONE, .flags = kind == H_INIT ? 0 : SYM_PRIVATE}));
  vpush(Help, ((Helper){kind, (u8)from, (u8)to, M->sym.n - 1}));
  return M->sym.n - 1;
}
static u32 call(u32 sym, const u32 *v, u32 n) {
  u32 g = M->sym.p[sym].sig;
  return emit((Ins){.op = OP_CALL, .ty = M->sig.p[g].ret.ty, .sym = sym, .sig = g, .list = ir_list(F, v, n), .nlist = n});
}
static u32 form_at(const Key *k) { return k ? k->form : LIN; }
static u32 key_m(const Key *k) { return k ? k->m : num(T_I64, 0); }

static u8 int_ty(u32 w) { return w == 1 ? T_I8 : w == 2 ? T_I16 : w == 4 ? T_I32 : w == 8 ? T_I64 : T_I128; }

static void copy_bytes(u32 d, const Key *kd, Align ad, u32 s, const Key *ks, Align as, u64 n) {
  if (!n) return;
  if (n > (M->opt.small ? 24 : 64)) {
    call(helper(H_COPY, form_at(ks), form_at(kd)), (u32[]){d, s, num(T_I64, n), key_m(ks), key_m(kd)}, 5);
    return;
  }
  for (u64 k = 0; k < n;) {
    u32 w = n - k >= 8 ? 8 : n - k >= 4 ? 4 : n - k >= 2 ? 2 : 1, x = 0;
    u32 p = at(s, k), q = at(d, k);
    Align aq = {ad.g, (u32)(ad.r + k) & (ad.g - 1)}, ap = {as.g, (u32)(as.r + k) & (as.g - 1)};
    if (ks) x = pad(ks, p, ap, w);
    if (kd) { u32 y = pad(kd, q, aq, w); x = x ? op2(OP_XOR, int_ty(w), x, y) : y; }
    u32 v = emit((Ins){.op = OP_LOAD, .ty = int_ty(w), .a = p, .align = 1});
    if (x) v = op2(OP_XOR, int_ty(w), v, x);
    emit((Ins){.op = OP_STORE, .a = q, .b = v, .align = 1}), k += w;
  }
}

static const Align Even = {8, 0};

static u32 temp(u64 size) {
  u32 v = ir_new(F, (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = (size + 7) / 8 * 8, .align = 16});
  vpush(Heads, v);
  return v;
}
static void wipe(u32 p, u64 n) {
  n = (n + 7) / 8 * 8;
  if (n > 64) { call(helper(H_DROP, 0, 0), (u32[]){p, num(T_I64, n)}, 2); return; }
  for (u64 k = 0; k < n; k += 8) emit((Ins){.op = OP_STORE, .flags = IF_VOLATILE, .a = at(p, k), .b = num(T_I64, 0), .align = 8});
}

static u32 nat_code(const Key *k, u32 value, u32 ct, u32 p, u32 size) {
  const Vect *t = vect(size);
  const char *type = M->ct.p[ct].name;
  if (k->form == LIN) {
    if (After && size == 16)
      return text(T_NAT, ct, IF_PURE, keep_text(xfmt("({ union { %s v_; %s p_; } x_ = {.v_ = $0}; x_.p_ ^= $1; x_.v_; })", type, t->word)),
                  (u32[]){value, wide_shadow(k, t, p)}, 2);
    u32 lanes = lanes_of(k, t);
    return text(T_NAT, ct, IF_PURE, keep_text(xfmt("({ union { %s v_; %s p_; } x_ = {.v_ = $0}; x_.p_ ^= $1 + $2; x_.v_; })", type, t->word)),
                (u32[]){value, shadow(k, p), lanes}, 3);
  }
  Buf b = {0};
  bprintf(&b, "({ union { %s v_; %s p_; } x_ = {.v_ = $0}; %s t_ = ($1 + (%s){", type, t->wide, t->wide, t->wide);
  for (u32 j = 0; j < size / 8; j++) bprintf(&b, "%s%u", j ? ", " : "", j);
  bputs(&b, "}) * $2; t_ ^= t_ >> 32; t_ *= $3; x_.p_ ^= t_ ^ t_ >> 29; x_.v_; })");
  u32 h = op2(OP_ADD, T_I64, opk(OP_LSHR, T_I64, op1(OP_P2I, T_I64, p), 3), k->ka);
  return text(T_NAT, ct, IF_PURE, keep_text(b.p), (u32[]){value, h, k->kb, num(T_I64, Mix2)}, 4);
}

static u32 shift(const Key *k, const Vect *t, u32 p, u32 base, const char *shape) {
  for (u32 j = 0; j < Elems.n; j++) if (Elems.p[j].cls == k->cls && Elems.p[j].shape == shape && Elems.p[j].from == base) return Elems.p[j].value;
  VecU *was = Out;
  u32 by = memo(k, t->ct, shape), v;
  if (p < Nold && base == Wide[p]) Out = After + p;
  v = sum(t, base, by), Out = was;
  vpush(Elems, ((Memo){k->cls, 0, v, shape, base}));
  return v;
}

static u32 weave_code(const Key *k, u32 value, u32 ct, const Weave *w) {
  u32 unit = w->lanes % 4 ? 2 : 4;
  const Vect *t = vect(4 * unit);
  u32 v[10] = {value, unit == 4 ? wide_shadow(k, t, w->addr) : sum(t, spread(t, shadow(k, w->addr)), lanes_of(k, t))}, n = 2;
  Buf b = {0};
  bprintf(&b, "({ union { %s v_; %s p_[%u]; } x_ = {.v_ = $0};", M->ct.p[ct].name, t->word, w->lanes / unit);
  for (u32 r = 0; r < w->lanes / unit; r++) {
    const int8_t *l = w->lane + unit * r;
    u32 kept = 0;
    bool plain = true;
    Buf c = {0}, mask = {0};
    bprintf(&c, "$0 * (%s){", t->word), bprintf(&mask, " & (%s){", t->word);
    for (u32 j = 0; j < unit; j++) {
      kept += l[j] >= 0, plain &= l[j] < 0 || l[j] == (int)j;
      bprintf(&c, "%s%uu", j ? ", " : "", l[j] < 0 ? 0 : (u32)(l[j] - (int)j)), bprintf(&mask, "%s%s", j ? ", " : "", l[j] < 0 ? "0" : "~0u");
    }
    if (kept) {
      bputs(&c, "}"), bputs(&mask, "}");
      bprintf(&b, " x_.p_[%u] ^= ", r);
      if (plain) bputs(&b, "$1");
      else v[n] = shift(k, t, w->addr, v[1], keep_text(c.p)), bprintf(&b, "$%u", n++);
      bprintf(&b, "%s;", kept < unit ? mask.p : "");
    }
    free(mask.p);
  }
  bputs(&b, " x_.v_; })");
  return text(T_NAT, ct, IF_PURE, keep_text(b.p), v, n);
}

static bool nat_fits(const Key *k, Align a, u32 size) {
  u32 unit = k->form == LIN ? 4 : 8;
  return (size == 8 || size == 16 || size == 32 || size == 64) && a.g >= unit && !(a.r & (unit - 1));
}

static void turn_load(u32 v) {
  Ins i = F->ins.p[v];
  const Key *k = key_at(i.a);
  if (!k) { vpush(*Out, v); return; }
  Align a = align_of(Fi, i.a);
  u32 w = ty_size(M, &i);
  Touched++;
  if (i.ty == T_NAT && !nat_fits(k, a, w)) {
    u32 t = temp(w);
    copy_bytes(t, NULL, Even, i.a, k, a, w);
    F->ins.p[v].a = t, vpush(*Out, v), wipe(t, w);
    return;
  }
  Ins raw = i, now = {.op = OP_XOR, .ty = i.ty, .line = i.line};
  if (i.ty != T_NAT) raw.ty = int_ty(w), raw.ct = 0;
  u32 l = emit(raw), x;
  if (i.ty == T_NAT) {
    x = nat_code(k, l, i.ct, i.a, w);
    now = F->ins.p[x], Out->n--;
  } else {
    x = pad(k, i.a, a, w);
    if (i.ty == raw.ty) now.a = l, now.b = x;
    else now.op = i.ty == T_PTR ? OP_I2P : OP_BITCAST, now.a = op2(OP_XOR, raw.ty, l, x);
  }
  F->ins.p[v] = now, vpush(*Out, v);
}

static void turn_store(u32 v) {
  Ins i = F->ins.p[v];
  const Key *k = key_at(i.a);
  if (!k) { vpush(*Out, v); return; }
  Align a = align_of(Fi, i.a);
  const Ins b = F->ins.p[i.b];
  u32 w = ty_size(M, &b), x = i.b;
  Touched++;
  if (b.ty == T_NAT) {
    if (!nat_fits(k, a, w)) {
      u32 t = temp(w);
      F->ins.p[v].a = t, vpush(*Out, v);
      copy_bytes(i.a, k, a, t, NULL, Even, w), wipe(t, w);
      return;
    }
    x = nat_code(k, i.b, b.ct, i.a, w);
  } else {
    u8 t = int_ty(w);
    if (b.ty != t) x = op1(b.ty == T_PTR ? OP_P2I : OP_BITCAST, t, x);
    x = op2(OP_XOR, t, x, pad(k, i.a, a, w));
  }
  F->ins.p[v].b = x, vpush(*Out, v);
}

static void turn_weave(u32 v, const Weave *w) {
  const Key *k = key_at(w->addr);
  if (!k) { vpush(*Out, v); return; }
  Ins i = F->ins.p[v];
  Touched++;
  if (!w->store) {
    u32 l = emit(i), x = weave_code(k, l, i.ct, w);
    F->ins.p[v] = F->ins.p[x], Out->n--, vpush(*Out, v);
    return;
  }
  u32 x = weave_code(k, w->value, F->ins.p[w->value].ct, w), l[10];
  for (u32 j = 0; j < i.nlist; j++) l[j] = F->pool.p[i.list + j] == w->value ? x : F->pool.p[i.list + j];
  u32 list = ir_list(F, l, i.nlist);
  F->ins.p[v].list = list, vpush(*Out, v);
}

static void set_bytes(u32 d, const Key *k, Align a, u64 n, u8 byte) {
  u64 fill = byte * 0x0101010101010101ull;
  if (n > (M->opt.small ? 32 : 64)) { call(helper(H_SET, 0, k->form), (u32[]){d, num(T_I64, n), num(T_I64, fill), k->m}, 4); return; }
  for (u64 j = 0; j < n;) {
    u32 w = n - j >= 8 ? 8 : n - j >= 4 ? 4 : n - j >= 2 ? 2 : 1, p = at(d, j);
    u32 x = pad(k, p, (Align){a.g, (u32)(a.r + j) & (a.g - 1)}, w);
    if (byte) x = opk(OP_XOR, int_ty(w), x, w == 8 ? fill : fill & ((1ull << 8 * w) - 1));
    emit((Ins){.op = OP_STORE, .a = p, .b = x, .align = 1}), j += w;
  }
}

static void become(u32 v, Ins i) { i.line = F->ins.p[v].line, F->ins.p[v] = i, vpush(*Out, v); }
static void become_copy(u32 v, u32 a) {
  if (F->ins.p[v].ty) become(v, (Ins){.op = OP_COPY, .ty = F->ins.p[v].ty, .a = a});
}
static u32 wide(u32 v) {
  u8 t = F->ins.p[v].ty;
  return t == T_I64 ? v : op1(t > T_I64 ? OP_TRUNC : OP_ZEXT, T_I64, v);
}

static bool turn_mover(u32 v, const char *name) {
  Ins i = F->ins.p[v];
  if (!SPEC(Movers, name)) return false;
  u32 d = arg_of(F, &i, 0), s = arg_of(F, &i, 1);
  bool copy = strstr(name, "cpy") || strstr(name, "move"), cat = strstr(name, "cat"), zero = !strcmp(name, "bzero");
  const Key *kd = key_at(d), *ks = copy || cat ? key_at(s) : NULL;
  if (!kd && !ks) return false;
  Touched++;
  if (cat || (copy && strstr(name, "str"))) {
    call(helper(cat ? H_SCAT : H_SCPY, form_at(ks), form_at(kd)), (u32[]){d, s, key_m(ks), key_m(kd)}, 4);
  } else if (copy) {
    u64 n;
    if (const_of(F, arg_of(F, &i, 2), &n) && n <= 64 && !strstr(name, "move")) copy_bytes(d, kd, align_of(Fi, d), s, ks, align_of(Fi, s), n);
    else call(helper(H_COPY, form_at(ks), form_at(kd)), (u32[]){d, s, wide(arg_of(F, &i, 2)), key_m(ks), key_m(kd)}, 5);
  } else {
    u64 b = 0, n;
    u32 len = arg_of(F, &i, zero ? 1 : 2);
    bool flat = zero || const_of(F, s, &b);
    if (flat && const_of(F, len, &n) && n <= 64) set_bytes(d, kd, align_of(Fi, d), n, (u8)b);
    else {
      u32 fill = flat ? num(T_I64, (b & 255) * 0x0101010101010101ull) :
        opk(OP_MUL, T_I64, opk(OP_AND, T_I64, wide(s), 255), 0x0101010101010101ull);
      call(helper(H_SET, 0, kd->form), (u32[]){d, wide(len), fill, kd->m}, 4);
    }
  }
  become_copy(v, d);
  return true;
}

static bool turn_maker(u32 v, const char *name) {
  if (!SPEC(Makers, name)) return false;
  Ins i = F->ins.p[v];
  const Key *k = key_at(v);
  if (!strcmp(name, "strdup")) {
    const Key *s = key_at(arg_of(F, &i, 0));
    if (!k && !s) return false;
    u32 x = call(helper(H_DUP, form_at(s), form_at(k)), (u32[]){arg_of(F, &i, 0), key_m(s), key_m(k)}, 3);
    Out->n--, become(v, F->ins.p[x]);
    return true;
  }
  if (!k) return false;
  if (!strcmp(name, "realloc")) {
    u32 x = call(helper(H_GROW, k->form, k->form), (u32[]){arg_of(F, &i, 0), wide(arg_of(F, &i, 1)), k->m}, 3);
    Out->n--, become(v, F->ins.p[x]);
    return true;
  }
  vpush(*Out, v);
  u32 n = 0;
  if (!strcmp(name, "calloc")) n = op2(OP_MUL, T_I64, wide(arg_of(F, &i, 0)), wide(arg_of(F, &i, 1)));
  if (!strcmp(name, "mmap")) n = wide(arg_of(F, &i, 1));
  if (n) call(helper(H_SET, 0, k->form), (u32[]){v, n, num(T_I64, 0), k->m}, 4);
  return true;
}

typedef struct { u32 arg, temp, size; char kind; const Key *key; bool held; } Bounce;

static void turn_call(u32 v) {
  Ins i = F->ins.p[v];
  const Sig g = M->sig.p[i.sig];
  const char *name = callee_name(&i), *spec = SPEC(Exts, name);
  if (turn_mover(v, name) || turn_maker(v, name)) return;
  Vec(Bounce) bs = {0};
  VecU l = {0};
  u32 first = 0, origin = 0, end = 0;
  for (u32 j = 0; j < i.nlist; j++) {
    u32 a = F->pool.p[i.list + j];
    vpush(l, a);
    const Key *k = key_at(a);
    if (j < g.narg && g.arg[j].agg) {
      if (!k) continue;
      u32 n = M->ct.p[g.arg[j].ct].size, t = temp(n);
      copy_bytes(t, NULL, Even, a, k, align_of(Fi, a), n);
      l.p[j] = t, vpush(bs, ((Bounce){a, t, n, 'a', NULL, false}));
      continue;
    }
    if (!spec) continue;
    Region r = arg_region(F, Fi, &i, spec, j);
    if (r.kind == 'p' && (k || first)) {
      end = temp(8), l.p[j] = end, emit((Ins){.op = OP_STORE, .a = end, .b = num(T_PTR, 0), .align = 8});
      vpush(bs, ((Bounce){a, end, 8, 'p', k, false}));
      continue;
    }
    if (!k || r.kind == '.' || r.kind == 'c' || r.kind == 'e') continue;
    u32 n = 0, t;
    if (r.kind == 's' || r.kind == 'z') t = call(helper(H_STR, k->form, 0), (u32[]){a, num(T_I64, ~0ull), k->m}, 3);
    else if (r.kind == 'S') t = call(helper(H_STR, k->form, 0), (u32[]){a, wide(arg_of(F, &i, r.a)), k->m}, 3);
    else {
      n = r.kind == 'o' ? num(T_I64, r.a) : wide(arg_of(F, &i, r.a));
      if (r.kind != 'o' && r.b != NONE) n = op2(OP_MUL, T_I64, n, wide(arg_of(F, &i, r.b)));
      t = call(helper(H_IN, k->form, 0), (u32[]){a, n, k->m}, 3);
    }
    if (!j) first = t, origin = a;
    l.p[j] = t, vpush(bs, ((Bounce){a, t, n, r.kind, k, true}));
  }
  const Key *kc = i.c && g.ret.agg ? key_at(i.c) : NULL;
  if (!bs.n && !kc) { vpush(*Out, v), free(l.p); return; }
  Touched++;
  Ins c = i;
  u32 room = kc ? temp(M->ct.p[g.ret.ct].size) : 0;
  c.list = ir_list(F, l.p, l.n);
  if (kc) c.c = room;
  char how = spec ? strchr(spec, '>')[1] : 0;
  bool moved = i.ty && first && (how == 'i' || how == '=');
  u32 r = v;
  if (moved) r = emit(c);
  else F->ins.p[v] = c, vpush(*Out, v);
  if (kc) copy_bytes(i.c, kc, align_of(Fi, i.c), room, NULL, Even, M->ct.p[g.ret.ct].size), wipe(room, M->ct.p[g.ret.ct].size);
  u32 gap = first ? op2(OP_SUB, T_I64, op1(OP_P2I, T_I64, origin), op1(OP_P2I, T_I64, first)) : 0;
  if (moved && how == '=') become_copy(v, origin);
  else if (moved) become(v, (Ins){.op = OP_SELECT, .ty = T_PTR, .a = opk(OP_NE, T_I32, op1(OP_P2I, T_I64, r), 0), .b = op2(OP_PADD, T_PTR, r, gap), .c = r});
  for (u32 j = 0; j < bs.n; j++) {
    const Bounce *b = bs.p + j;
    if (b->kind == 'a') wipe(b->temp, b->size);
    if (b->kind == 'p') {
      u32 e = emit((Ins){.op = OP_LOAD, .ty = T_I64, .a = b->temp, .align = 8});
      if (first) e = op2(OP_ADD, T_I64, e, gap);
      call(helper(H_PUT, 0, form_at(b->key)), (u32[]){b->arg, e, key_m(b->key)}, 3), wipe(b->temp, 8);
    }
    if (b->kind == 'w' || b->kind == 'W' || b->kind == 'o') call(helper(H_OUT, 0, b->key->form), (u32[]){b->arg, b->temp, b->size, b->key->m}, 4);
    if (b->kind == 'z') call(helper(H_SCPY, LIN, b->key->form), (u32[]){b->arg, b->temp, num(T_I64, 0), b->key->m}, 4);
  }
  for (u32 j = 0; j < bs.n; j++) if (bs.p[j].held) call(helper(H_DROP, 1, 0), (u32[]){bs.p[j].temp, bs.p[j].size ? bs.p[j].size : num(T_I64, ~0ull)}, 2);
  free(bs.p), free(l.p);
}

static void turn(u32 v) {
  Ins i = F->ins.p[v];
  Weave w;
  switch (i.op) {
  case OP_LOAD: turn_load(v); return;
  case OP_STORE: turn_store(v); return;
  case OP_MCOPY: {
    const Key *d = key_at(i.a), *s = key_at(i.b);
    if (!d && !s) break;
    Touched++, copy_bytes(i.a, d, align_of(Fi, i.a), i.b, s, align_of(Fi, i.b), i.imm);
    return;
  }
  case OP_MSET: {
    const Key *d = key_at(i.a);
    if (!d) break;
    Touched++, set_bytes(i.a, d, align_of(Fi, i.a), i.imm, (u8)i.hi);
    return;
  }
  case OP_NATIVE: if (weave_op(F, &i, &w)) { turn_weave(v, &w); return; } break;
  case OP_CALL: case OP_ICALL: turn_call(v); return;
  case OP_RET: {
    if (!i.a || !M->sig.p[F->sig].ret.agg) break;
    const Key *k = key_at(i.a);
    if (!k) break;
    u32 n = M->ct.p[M->sig.p[F->sig].ret.ct].size, t = temp(n);
    copy_bytes(t, NULL, Even, i.a, k, align_of(Fi, i.a), n), F->ins.p[v].a = t;
    break;
  }
  default: break;
  }
  vpush(*Out, v);
}

static void place(VecU *l, u32 v) {
  vpush(*l, v);
  if (v < Nold) for (u32 k = 0; k < After[v].n; k++) vpush(*l, After[v].p[k]);
}

static void rewrite(void) {
  F = M->fn.p + Fi, Nold = F->ins.n;
  u32 nb = F->blk.n;
  VecU *list = zalloc(nb * sizeof *list);
  After = zalloc(Nold * sizeof *After), Front = zalloc((nb + 1) * sizeof *Front), Shadow = zalloc(Nold * sizeof *Shadow), Wide = zalloc(Nold * sizeof *Wide);
  Home = zalloc(Nold * sizeof *Home), Start.n = Heads.n = Keys.n = Memos.n = Elems.n = 0;
  Sess = ir_new(F, (Ins){.op = OP_PHI, .ty = T_I64});
  for (u32 b = 0; b < nb; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) Home[F->blk.p[b].ins.p[k]] = b;
  VecU copies = {0};
  for (u32 b = 0; b < nb; b++)
    for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
      u32 v = F->blk.p[b].ins.p[k];
      Ins i = F->ins.p[v];
      Out = list + b;
      if (i.op == OP_SLOT) {
        if (key_at(v)) F->ins.p[v].align = MAX(i.align, 8);
        vpush(Heads, v);
      } else if (i.op == OP_PARAM) {
        const Sig *s = M->sig.p + F->sig;
        const Key *key = s->arg[i.imm].agg ? key_at(v) : NULL;
        vpush(Heads, v);
        if (!key) continue;
        const Ctype *t = M->ct.p + s->arg[i.imm].ct;
        F->ins.p[v] = (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = MAX(t->size, 1), .align = MAX(t->align, 8), .line = i.line};
        u32 p = ir_new(F, i), size = t->size;
        vpush(Heads, p), Out = &copies;
        copy_bytes(v, key, Even, p, NULL, (Align){1, 0}, size), wipe(p, size / 8 * 8);
      } else turn(v);
    }
  bool keyed = Keys.n;
  u32 slow = 0, body = 0;
  if (keyed) {
    vpush(F->blk, ((Block){.loop = NONE})), vpush(F->blk, ((Block){.loop = NONE}));
    body = nb, slow = nb + 1;
  }
  for (u32 b = 0; b < nb; b++) {
    VecU l = {0}, late = {0};
    if (!b) {
      for (u32 k = 0; k < Heads.n; k++) vpush(l, Heads.p[k]);
      if (keyed) {
        Out = &l;
        u32 got = text(T_I64, 0, IF_READS, xfmt("__atomic_load_n(&%s, __ATOMIC_ACQUIRE)", Cell_name), NULL, 0);
        u32 c = opk(OP_NE, T_I32, got, 0);
        emit((Ins){.op = OP_BR, .flags = IF_LIKELY, .a = c, .t = {body, slow}});
        F->blk.p[0].ins.n = 0;
        for (u32 k = 0; k < l.n; k++) vpush(F->blk.p[0].ins, l.p[k]);
        Out = &F->blk.p[slow].ins;
        u32 made = call(helper(H_INIT, 0, 0), NULL, 0);
        emit((Ins){.op = OP_JMP, .t = {body}});
        u32 at = ir_list(F, (u32[]){0, got, slow, made}, 4);
        F->ins.p[Sess].list = at, F->ins.p[Sess].nlist = 4;
        l.n = 0, vpush(l, Sess);
        for (u32 k = 0; k < Start.n; k++) vpush(l, Start.p[k]);
      }
      for (u32 k = 0; k < Heads.n; k++) if (Heads.p[k] < Nold) for (u32 j = 0; j < After[Heads.p[k]].n; j++) vpush(l, After[Heads.p[k]].p[j]);
      for (u32 k = 0; k < copies.n; k++) vpush(l, copies.p[k]);
    }
    u32 k = 0;
    for (; k < list[b].n && F->ins.p[list[b].p[k]].op == OP_PHI; k++) {
      u32 v = list[b].p[k];
      vpush(l, v);
      if (v < Nold) for (u32 j = 0; j < After[v].n; j++) vpush(late, After[v].p[j]);
    }
    for (u32 j = 0; j < Front[b].n; j++) vpush(l, Front[b].p[j]);
    for (u32 j = 0; j < late.n; j++) vpush(l, late.p[j]);
    for (; k < list[b].n; k++) place(&l, list[b].p[k]);
    u32 to = !b && keyed ? body : b;
    free(F->blk.p[to].ins.p), F->blk.p[to].ins.p = l.p, F->blk.p[to].ins.n = l.n, F->blk.p[to].ins.cap = l.cap;
    free(late.p), free(list[b].p);
  }
  if (keyed)
    for (u32 b = 1; b < F->blk.n; b++)
      for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
        Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
        if (i->op != OP_PHI) break;
        if (b != body) for (u32 j = 0; j < i->nlist; j += 2) if (!F->pool.p[i->list + j]) F->pool.p[i->list + j] = body;
      }
  for (u32 v = 0; v < Nold; v++) free(After[v].p);
  for (u32 b = 0; b < nb; b++) free(Front[b].p);
  for (u32 k = 0; k < Keys.n; k++) free(Keys.p[k]);
  free(After), free(Front), free(Shadow), free(Wide), free(Home), free(list), free(copies.p);
  After = Front = NULL, Out = NULL, Keys.n = Memos.n = 0;
}

typedef struct { u32 pre, head, exit, i, step; } Loopy;

static u32 block(void) {
  vpush(F->blk, (Block){.loop = NONE});
  return F->blk.n - 1;
}
static void jump(u32 b) { emit((Ins){.op = OP_JMP, .t = {b}}); }
static void branch(u32 c, u32 yes, u32 no) { emit((Ins){.op = OP_BR, .a = c, .t = {yes, no}}), Cur = yes; }
static void ret(u32 v) { emit((Ins){.op = OP_RET, .a = v}); }

static Loopy loop_open(u32 from, u32 to, u32 step) {
  Loopy l = {.pre = Cur, .head = block(), .step = step};
  jump(l.head), Cur = l.head;
  l.i = emit((Ins){.op = OP_PHI, .ty = T_I64});
  u32 a = ir_list(F, (u32[]){l.pre, from, 0, 0}, 4);
  F->ins.p[l.i].list = a, F->ins.p[l.i].nlist = 4;
  u32 body = block();
  l.exit = block();
  branch(op2(OP_ULT, T_I32, l.i, to), body, l.exit);
  return l;
}
static void loop_shut(Loopy l) {
  u32 n = opk(OP_ADD, T_I64, l.i, l.step), a = F->ins.p[l.i].list;
  F->pool.p[a + 2] = Cur, F->pool.p[a + 3] = n;
  jump(l.head), Cur = l.exit;
}

static u32 fetch(u32 p, u32 w) { return emit((Ins){.op = OP_LOAD, .ty = int_ty(w), .a = p, .align = 1}); }
static void keep(u32 p, u32 v) { emit((Ins){.op = OP_STORE, .a = p, .b = v, .align = 1}); }
static u32 move(u32 p, u32 i) { return op2(OP_PADD, T_PTR, p, i); }
static const Align Odd = {1, 0};

static void swap_at(u32 d, const Key *kd, u32 s, const Key *ks, Align a, u32 w) {
  u32 x = op2(OP_XOR, int_ty(w), pad(ks, s, a, w), pad(kd, d, a, w));
  keep(d, op2(OP_XOR, int_ty(w), fetch(s, w), x));
}

static void make_copy(const u32 *p, const Key *ks, const Key *kd) {
  u32 d = p[0], s = p[1], n = p[2], z = num(T_I64, 0), x = op1(OP_P2I, T_I64, d), y = op1(OP_P2I, T_I64, s);
  u32 back = op2(OP_ULT, T_I32, op2(OP_SUB, T_I64, x, y), n);
  u32 odd = opk(OP_NE, T_I32, opk(OP_AND, T_I64, op2(OP_OR, T_I64, op2(OP_OR, T_I64, x, y), n), 3), 0);
  u32 slow = block(), fast = block(), up = block(), down = block();
  branch(op2(OP_OR, T_I32, back, odd), slow, fast), Cur = fast;
  u32 ts = ks->form == LIN ? line(ks, s) : 0, td = kd->form == LIN ? line(kd, d) : 0;
  Loopy l = loop_open(z, opk(OP_LSHR, T_I64, n, 2), 1);
  u32 off = opk(OP_SHL, T_I64, l.i, 2), j = op1(OP_TRUNC, T_I32, l.i), a = move(s, off), b = move(d, off);
  u32 ps = ts ? op2(OP_ADD, T_I32, ts, op2(OP_MUL, T_I32, j, ks->k1)) : pad(ks, a, (Align){4, 0}, 4);
  u32 pd = td ? op2(OP_ADD, T_I32, td, op2(OP_MUL, T_I32, j, kd->k1)) : pad(kd, b, (Align){4, 0}, 4);
  u32 v = emit((Ins){.op = OP_LOAD, .ty = T_I32, .a = a, .align = 4});
  emit((Ins){.op = OP_STORE, .a = b, .b = op2(OP_XOR, T_I32, v, op2(OP_XOR, T_I32, ps, pd)), .align = 4});
  loop_shut(l), ret(0);
  Cur = slow;
  u32 whole = opk(OP_AND, T_I64, n, ~7ull), rest = op2(OP_SUB, T_I64, n, whole);
  branch(back, down, up), Cur = up;
  l = loop_open(z, whole, 8), swap_at(move(d, l.i), kd, move(s, l.i), ks, Odd, 8), loop_shut(l);
  l = loop_open(whole, n, 1), swap_at(move(d, l.i), kd, move(s, l.i), ks, Odd, 1), loop_shut(l), ret(0);
  Cur = down;
  u32 last = opk(OP_SUB, T_I64, n, 1), top = opk(OP_SUB, T_I64, whole, 8);
  l = loop_open(z, rest, 1), off = op2(OP_SUB, T_I64, last, l.i), swap_at(move(d, off), kd, move(s, off), ks, Odd, 1), loop_shut(l);
  l = loop_open(z, whole, 8), off = op2(OP_SUB, T_I64, top, l.i), swap_at(move(d, off), kd, move(s, off), ks, Odd, 8), loop_shut(l), ret(0);
}

static void make_set(const u32 *p, const Key *k) {
  u32 d = p[0], n = p[1], fill = p[2], z = num(T_I64, 0), x = op1(OP_P2I, T_I64, d);
  u32 go = block(), stop = block();
  branch(op2(OP_ULT, T_I32, num(T_I64, 1), opk(OP_ADD, T_I64, x, 1)), go, stop), Cur = stop, ret(0), Cur = go;
  u32 head = opk(OP_AND, T_I64, op1(OP_NEG, T_I64, x), 3), small = op2(OP_ULT, T_I32, n, head);
  head = emit((Ins){.op = OP_SELECT, .ty = T_I64, .a = small, .b = n, .c = head});
  u32 words = opk(OP_LSHR, T_I64, op2(OP_SUB, T_I64, n, head), 2), q = move(d, head);
  u32 b1 = op1(OP_TRUNC, T_I8, fill), b4 = op1(OP_TRUNC, T_I32, fill);
  Loopy l = loop_open(z, head, 1);
  u32 a = move(d, l.i);
  keep(a, op2(OP_XOR, T_I8, b1, pad(k, a, Odd, 1))), loop_shut(l);
  u32 t = k->form == LIN ? line(k, q) : 0;
  l = loop_open(z, words, 1), a = move(q, opk(OP_SHL, T_I64, l.i, 2));
  u32 v = t ? op2(OP_ADD, T_I32, t, op2(OP_MUL, T_I32, op1(OP_TRUNC, T_I32, l.i), k->k1)) : pad(k, a, (Align){4, 0}, 4);
  emit((Ins){.op = OP_STORE, .a = a, .b = op2(OP_XOR, T_I32, v, b4), .align = 4}), loop_shut(l);
  l = loop_open(op2(OP_ADD, T_I64, head, opk(OP_SHL, T_I64, words, 2)), n, 1), a = move(d, l.i);
  keep(a, op2(OP_XOR, T_I8, b1, pad(k, a, Odd, 1))), loop_shut(l), ret(0);
}

static void make_rekey(const u32 *p, const Key *k) {
  Key b = key_open(MIX, p[2]);
  Loopy l = loop_open(num(T_I64, 0), p[1], 8);
  u32 a = move(p[0], l.i), x = blend(opk(OP_LSHR, T_I64, l.i, 3), b.ka, b.kb), y = pad(k, a, Even, 8);
  keep(a, op2(OP_XOR, T_I64, fetch(a, 8), op2(OP_XOR, T_I64, x, y))), loop_shut(l), ret(0);
}

static u32 span_of(u32 s, const Key *k, u32 max) {
  Loopy l = loop_open(num(T_I64, 0), max, 1);
  u32 a = move(s, l.i), more = block(), done = block();
  u32 c = op2(OP_XOR, T_I8, fetch(a, 1), pad(k, a, Odd, 1)), from = Cur;
  branch(opk(OP_NE, T_I32, c, 0), more, done), loop_shut(l), jump(done), Cur = done;
  (void)from;
  u32 n = emit((Ins){.op = OP_PHI, .ty = T_I64}), list = ir_list(F, (u32[]){from, l.i, l.exit, l.i}, 4);
  F->ins.p[n].list = list, F->ins.p[n].nlist = 4;
  return n;
}
static u32 grab(u32 n) {
  u32 t = text(T_PTR, 0, 0, "__builtin_malloc($0)", &n, 1), ok = block(), bad = block();
  branch(opk(OP_NE, T_I32, op1(OP_P2I, T_I64, t), 0), ok, bad), Cur = bad;
  text(T_VOID, 0, 0, "__builtin_trap()", NULL, 0), emit((Ins){.op = OP_UNREACHABLE}), Cur = ok;
  return t;
}
static void if_null(u32 p, u32 value) {
  u32 go = block(), stop = block();
  branch(opk(OP_NE, T_I32, op1(OP_P2I, T_I64, p), 0), go, stop), Cur = stop, ret(value ? num(T_PTR, 0) : 0), Cur = go;
}
static void copy_call(u32 d, u32 s, u32 n, u32 fs, u32 ms, u32 fd, u32 md) {
  call(helper(H_COPY, fs, fd), (u32[]){d, s, n, ms, md}, 5);
}

static void make_drop(const u32 *p, bool held) {
  if_null(p[0], 0);
  u32 zero = num(T_I64, 0), text_end = block(), sized = block(), out = block(), more = block();
  branch(opk(OP_EQ, T_I32, p[1], ~0ull), text_end, sized);
  Loopy l = loop_open(zero, p[1], 1);
  u32 a = move(p[0], l.i), c = fetch(a, 1);
  emit((Ins){.op = OP_STORE, .flags = IF_VOLATILE, .a = a, .b = num(T_I8, 0), .align = 1});
  branch(opk(OP_NE, T_I32, c, 0), more, out), loop_shut(l), jump(out), Cur = sized;
  u32 whole = opk(OP_AND, T_I64, p[1], ~7ull);
  l = loop_open(zero, whole, 8);
  emit((Ins){.op = OP_STORE, .flags = IF_VOLATILE, .a = move(p[0], l.i), .b = zero, .align = 8}), loop_shut(l);
  l = loop_open(whole, p[1], 1);
  emit((Ins){.op = OP_STORE, .flags = IF_VOLATILE, .a = move(p[0], l.i), .b = num(T_I8, 0), .align = 1}), loop_shut(l);
  jump(out), Cur = out;
  if (held) text(T_VOID, 0, 0, "__builtin_free($0)", p, 1);
  ret(0);
}

static void make_grow(const u32 *p, u32 form) {
  u32 none = opk(OP_EQ, T_I32, op1(OP_P2I, T_I64, p[0]), 0), zero = opk(OP_EQ, T_I32, p[1], 0), odd = block(), go = block();
  branch(op2(OP_OR, T_I32, none, zero), odd, go);
  ret(text(T_PTR, 0, 0, "__builtin_realloc($0, $1)", p, 2));
  Cur = go;
  u32 t = text(T_PTR, 0, 0, "__builtin_malloc($0)", p + 1, 1), ok = block(), bad = block();
  branch(opk(OP_NE, T_I32, op1(OP_P2I, T_I64, t), 0), ok, bad), Cur = bad, ret(num(T_PTR, 0)), Cur = ok;
#ifdef __APPLE__
  u32 was = text(T_I64, 0, IF_READS, "malloc_size($0)", p, 1);
#else
  u32 was = text(T_I64, 0, IF_READS, "malloc_usable_size($0)", p, 1);
#endif
  u32 n = emit((Ins){.op = OP_SELECT, .ty = T_I64, .a = op2(OP_ULT, T_I32, was, p[1]), .b = was, .c = p[1]});
  copy_call(t, p[0], n, form, p[2], form, p[2]);
  text(T_VOID, 0, 0, "__builtin_free($0)", p, 1), ret(t);
}

typedef struct { u32 cls, sym, size; u64 key; } Blob;
typedef struct { u32 cls, sym, off, to; i64 add; } Link;
static Vec(Blob) Blobs;
static Vec(Link) Links;

static void make_init(void) {
  const char *load = xfmt("__atomic_load_n(&%s, __ATOMIC_ACQUIRE)", Cell_name), *lock = xfmt("__atomic_exchange_n(&%s, 1, __ATOMIC_ACQUIRE)", Lock_name);
  u32 done = block(), wait = block(), held = block(), idle = block(), make = block(), fail = block(), go = block();
  jump(wait), Cur = wait;
  u32 s = text(T_I64, 0, 0, load, NULL, 0);
  branch(opk(OP_NE, T_I32, s, 0), done, idle), ret(s), Cur = idle;
  u32 spin = block();
  branch(text(T_I32, 0, 0, lock, NULL, 0), spin, held), text(T_I32, 0, 0, "sched_yield()", NULL, 0), jump(wait);
  Cur = held;
  u32 again = text(T_I64, 0, 0, load, NULL, 0), late = block();
  branch(opk(OP_NE, T_I32, again, 0), late, make);
  text(T_VOID, 0, 0, xfmt("__atomic_store_n(&%s, 0, __ATOMIC_RELEASE)", Lock_name), NULL, 0), ret(again);
  Cur = make;
  u32 t = ir_new(F, (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = 8, .align = 8});
  vgrow(F->blk.p[0].ins, 1);
  memmove(F->blk.p[0].ins.p + 1, F->blk.p[0].ins.p, F->blk.p[0].ins.n * sizeof(u32)), F->blk.p[0].ins.p[0] = t, F->blk.p[0].ins.n++;
  u32 bad = text(T_I32, 0, 0, "getentropy($0, 8)", &t, 1), from = Cur;
  u32 got = emit((Ins){.op = OP_LOAD, .ty = T_I64, .a = t, .align = 8});
  branch(bad, fail, go);
  u32 weak = opk(OP_XOR, T_I64, opk(OP_MUL, T_I64, op1(OP_P2I, T_I64, t), rng(&R) | 1), rng(&R));
  jump(go), Cur = go;
  Sess = emit((Ins){.op = OP_PHI, .ty = T_I64});
  u32 l = ir_list(F, (u32[]){from, got, fail, weak}, 4);
  F->ins.p[Sess].list = l, F->ins.p[Sess].nlist = 4;
  Sess = opk(OP_OR, T_I64, Sess, 1);
  for (u32 k = 0; k < Blobs.n; k++) {
    const Blob b = Blobs.p[k];
    const Key *key = key_of(b.cls);
    u32 a = emit((Ins){.op = OP_ADDR, .ty = T_PTR, .sym = b.sym}), n = num(T_I64, b.size);
    if (b.key) call(helper(H_REKEY, 0, key->form), (u32[]){a, n, num(T_I64, b.key), key->m}, 4);
    else call(helper(H_SET, 0, key->form), (u32[]){a, n, num(T_I64, 0), key->m}, 4);
  }
  for (u32 k = 0; k < Links.n; k++) {
    Link x = Links.p[k];
    const Key *key = key_of(x.cls);
    if (Moved_to.p[x.to] != NONE) x.add += Moved_at.p[x.to], x.to = Moved_to.p[x.to];
    u32 a = at(emit((Ins){.op = OP_ADDR, .ty = T_PTR, .sym = x.sym}), x.off), v = emit((Ins){.op = OP_ADDR, .ty = T_PTR, .sym = x.to, .imm = (u64)x.add});
    keep(a, op2(OP_XOR, T_I64, op1(OP_P2I, T_I64, v), pad(key, a, x.off % 8 ? Odd : Even, 8)));
  }
  emit((Ins){.op = OP_STORE, .flags = IF_VOLATILE, .a = t, .b = num(T_I64, 0), .align = 8});
  text(T_VOID, 0, 0, xfmt("__atomic_store_n(&%s, $0, __ATOMIC_RELEASE)", Cell_name), &Sess, 1), ret(Sess);
}

static void make_helper(u32 k) {
  const Helper h = Help.p[k];
  u32 g = M->sym.p[h.sym].sig, n = M->sig.p[g].narg, p[5];
  const char **param = xalloc(NULL, (n + 1) * sizeof *param);
  for (u32 j = 0; j < n; j++) param[j] = hard_ident(M);
  vpush(M->fn, ((Fn){.name = M->sym.p[h.sym].name, .sym = h.sym, .sig = g, .level = M->opt.level, .param = param,
    .flags = h.kind == H_INIT ? FN_SYNTH : FN_SYNTH | FN_INTERNAL}));
  M->sym.p[h.sym].fn = M->fn.n - 1, F = M->fn.p + M->fn.n - 1, Out = NULL, Keys.n = Memos.n = 0, Nold = 0;
  Cur = block();
  for (u32 j = 0; j < n; j++) p[j] = emit((Ins){.op = OP_PARAM, .ty = M->sig.p[g].arg[j].ty, .imm = j});
  Key ks = {0}, kd = {0};
  if (h.kind == H_COPY) ks = key_open(h.from, p[3]), kd = key_open(h.to, p[4]);
  if (h.kind == H_SET || h.kind == H_REKEY) kd = key_open(h.to, p[3]);
  if (h.kind == H_STR || h.kind == H_IN) ks = key_open(h.from, p[2]);
  if (h.kind == H_DUP) ks = key_open(h.from, p[1]);
  if (h.kind == H_SCPY || h.kind == H_SCAT) ks = key_open(h.from, p[2]);
  if (h.kind == H_SCAT) kd = key_open(h.to, p[3]);
  if (h.kind == H_PUT) kd = key_open(h.to, p[2]);
  ks.cls = NONE - 1, kd.cls = NONE - 2;
  switch (h.kind) {
  case H_COPY: make_copy(p, &ks, &kd); break;
  case H_SET: make_set(p, &kd); break;
  case H_REKEY: make_rekey(p, &kd); break;
  case H_STR: case H_DUP: {
    if_null(p[0], 1);
    u32 max = h.kind == H_STR ? p[1] : num(T_I64, ~0ull), len = span_of(p[0], &ks, max), t = grab(opk(OP_ADD, T_I64, len, 1));
    u32 fd = h.kind == H_DUP ? h.to : LIN, md = h.kind == H_DUP ? p[2] : num(T_I64, 0), ms = h.kind == H_DUP ? p[1] : p[2];
    copy_call(t, p[0], len, h.from, ms, fd, md);
    call(helper(H_SET, 0, fd), (u32[]){move(t, len), num(T_I64, 1), num(T_I64, 0), md}, 4), ret(t);
    break;
  }
  case H_IN: {
    if_null(p[0], 1);
    u32 t = grab(op2(OP_ADD, T_I64, p[1], op1(OP_ZEXT, T_I64, opk(OP_EQ, T_I32, p[1], 0))));
    copy_call(t, p[0], p[1], h.from, p[2], LIN, num(T_I64, 0)), ret(t);
    break;
  }
  case H_OUT: if_null(p[1], 0), copy_call(p[0], p[1], p[2], LIN, num(T_I64, 0), h.to, p[3]), ret(0); break;
  case H_DROP: make_drop(p, h.from); break;
  case H_GROW: make_grow(p, h.from); break;
  case H_SCPY: case H_SCAT: {
    u32 d = p[0], max = num(T_I64, ~0ull);
    if (h.kind == H_SCAT) d = move(d, span_of(d, &kd, max));
    copy_call(d, p[1], opk(OP_ADD, T_I64, span_of(p[1], &ks, max), 1), h.from, p[2], h.to, p[3]), ret(0);
    break;
  }
  case H_PUT: if_null(p[0], 0), keep(p[0], op2(OP_XOR, T_I64, p[1], pad(&kd, p[0], Odd, 8))), ret(0); break;
  case H_INIT: make_init(); break;
  }
  ir_preds(F);
}

static void shuffle(VecU *v) {
  for (u32 i = v->n; i > 1; i--) {
    u32 j = rng_below(&R, i), t = v->p[i - 1];
    v->p[i - 1] = v->p[j], v->p[j] = t;
  }
}

static void make_blob(u32 c, const VecU *obs, bool image) {
  u32 size = 0;
  Buf raw = {0};
  for (u32 k = 0; k < obs->n; k++) {
    const Sym *y = M->sym.p + Ob.p[obs->p[k]].ref;
    u32 al = MAX(MIN(y->align, 4096), 16);
    size = (size + al - 1) / al * al;
    Moved_to.p[Ob.p[obs->p[k]].ref] = M->sym.n, Moved_at.p[Ob.p[obs->p[k]].ref] = size;
    if (image) {
      while (raw.n < size) vpush(raw, 0);
      bput(&raw, y->bytes, y->size);
    }
    for (u32 j = 0; j < y->nrel; j++) vpush(Links, ((Link){c, M->sym.n, size + y->rel[j].off, y->rel[j].sym, y->rel[j].add}));
    size += y->size;
  }
  size = (size + 7) / 8 * 8;
  if (!size) return;
  u32 al = 16;
  for (u32 k = 0; k < obs->n; k++) al = MAX(al, MIN(M->sym.p[Ob.p[obs->p[k]].ref].align, 4096));
  const char *name = hard_ident(M);
  Blob b = {c, M->sym.n, size, image ? rng(&R) | 1 : 0};
  bprintf(&M->head, "static unsigned long %s[%u] %s __attribute__((aligned(%u)))", name, size / 8, hard_label(M, name), al);
  if (image) {
    while (raw.n < size) vpush(raw, 0);
    bputs(&M->head, " = {");
    for (u32 k = 0; k < size / 8; k++) {
      u64 w;
      memcpy(&w, raw.p + 8 * k, 8);
      bprintf(&M->head, "%s%#llxul", k ? k % 8 ? "," : ",\n" : "", (unsigned long long)(w ^ blend_now(k, b.key)));
    }
    bputs(&M->head, "}");
  }
  bputs(&M->head, ";\n"), free(raw.p);
  vpush(M->sym, ((Sym){.kind = SYM_DATA, .name = name, .fn = NONE, .size = size, .align = al, .flags = SYM_PRIVATE}));
  vpush(Blobs, b);
}

static void lay_out(void) {
  Moved_to.n = Moved_at.n = Blobs.n = Links.n = 0;
  for (u32 k = 0; k < M->sym.n; k++) vpush(Moved_to, NONE), vpush(Moved_at, 0);
  u32 n = Ob.n;
  VecU *part = zalloc(2 * n * sizeof *part), order = {0};
  for (u32 o = 0; o < n; o++) {
    if (Ob.p[o].kind != OB_DATA || !Ob.p[cls(o)].form) continue;
    const Sym *y = M->sym.p + Ob.p[o].ref;
    bool blank = !y->nrel;
    for (u32 k = 0; k < y->size && blank; k++) blank = !y->bytes[k];
    VecU *p = part + 2 * cls(o) + !blank;
    if (!p->n) vpush(order, (u32)(p - part));
    vpush(*p, o);
    if (y->kind == SYM_DATA) M->sym.p[Ob.p[o].ref].flags |= SYM_MOVED;
  }
  shuffle(&order);
  for (u32 k = 0; k < order.n; k++) shuffle(part + order.p[k]), make_blob(order.p[k] / 2, part + order.p[k], order.p[k] & 1), free(part[order.p[k]].p);
  free(part), free(order.p);
}

static void tally(void) {
  static const char *const kind[] = {"", "", "static", "local", "heap", "argument", "result"};
  for (u32 o = 1; o < Ob.n; o++) {
    const Obj *b = Ob.p + o, *c = Ob.p + cls(o);
    if (b->kind == OB_FUNC || b->kind == OB_RESULT || c->heat <= 0) continue;
    if (c->form) Encoded++;
    else Plainly++;
    if (!getenv("SECREC_MEM")) continue;
    const char *n = b->kind == OB_DATA ? M->sym.p[b->ref].name : NULL;
    fprintf(stderr, "%-8s %-16s %-20s line %-5u class %-4u %s mod %u heat %.3g%s%s%s\n", kind[b->kind], n ? n : b->kind == OB_DATA ? "<str>" : "", b->fn == NONE ? "" : M->fn.p[b->fn].name,
            b->kind == OB_SLOT || b->kind == OB_HEAP ? M->fn.p[b->fn].ins.p[b->ref].line : 0, cls(o), c->form == LIN ? "linear" : c->form == MIX ? "mixed" : "plain",
            b->mod, c->heat, b->flags & OF_ESCAPED ? " escaped" : "", b->flags & OF_OPEN ? " open" : "", c->flags & OF_PLAIN && !(b->flags & OF_ESCAPED) ? " class-plain" : "");
  }
}

static void forget(void) {
  for (u32 k = 0; k < Fi; k++) {
    for (u32 v = 0; v < Fx[k].nval; v++) free(Fx[k].val[v].p);
    for (u32 a = 0; a < M->sig.p[M->fn.p[k].sig].narg; a++) free(Fx[k].par[a].p);
    free(Fx[k].val), free(Fx[k].par), free(Fx[k].ret.p), free(Fx[k].cong), free(Fx[k].site);
  }
  for (u32 o = 0; o < Ob.n; o++) {
    for (u32 k = 0; k < Ob.p[o].cell.n; k++) free(Ob.p[o].cell.p[k].s.p);
    free(Ob.p[o].cell.p);
  }
  free(Fx), Fx = NULL, Ob.n = 0;
}

void mem_run(Module *m) {
  u32 n = m->fn.n;
  M = m, rng_seed(&R, m->opt.seed, "memory"), Help.n = Vects.n = 0, Encoded = Plainly = Touched = 0;
  Mix1 = rng(&R) | 1, Mix2 = rng(&R) | 1;
  analyse(), choose(), tally(), lay_out();
  Cell_name = hard_ident(m), Lock_name = hard_ident(m);
  for (u32 k = 0; k < n; k++) {
    Fi = k, F = m->fn.p + k;
    if (Fx[k].reached && F->blk.n) rewrite();
    F = m->fn.p + k;
    for (u32 v = 1; v < F->ins.n; v++) {
      Ins *i = F->ins.p + v;
      if (i->op == OP_ADDR && i->sym < Moved_to.n && Moved_to.p[i->sym] != NONE) i->imm += Moved_at.p[i->sym], i->sym = Moved_to.p[i->sym];
    }
  }
  if (Help.n) {
    u32 init = helper(H_INIT, 0, 0);
    bprintf(&m->head, "static unsigned long %s %s;\nstatic unsigned %s %s;\n", Cell_name, hard_label(m, Cell_name), Lock_name, hard_label(m, Lock_name));
    bputs(&m->head, "extern int sched_yield(void);\nextern int getentropy(void *, __SIZE_TYPE__);\n"
#ifdef __APPLE__
          "extern __SIZE_TYPE__ malloc_size(const void *);\n");
#else
          "extern __SIZE_TYPE__ malloc_usable_size(void *);\n");
#endif
    for (u32 k = 0; k < Help.n; k++) make_helper(k);
    const char *early = hard_ident(m), *f = m->sym.p[init].name;
    irc_ctor(&m->tail, early, hard_label(m, early));
    bprintf(&m->tail, "  (void)%s();\n}\n", f);
  }
  if (m->opt.stats) fprintf(stderr, "secrec: %u objects encoded, %u plain, %u accesses\n", Encoded, Plainly, Touched);
  Fi = n, forget();
}
