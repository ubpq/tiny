#include "hard.h"

static struct { char **p; u32 n, cap; } taken;

static bool take(const char *s) {
  if (2 * taken.n >= taken.cap) {
    char **old = taken.p;
    u32 cap = taken.cap;
    taken.cap = MAX(cap * 2, 1024), taken.p = xalloc(NULL, taken.cap * sizeof *old), taken.n = 0;
    memset(taken.p, 0, taken.cap * sizeof *old);
    for (u32 i = 0; i < cap; i++) if (old[i]) take(old[i]), free(old[i]);
    free(old);
  }
  u32 h = 2166136261u;
  for (const char *c = s; *c; c++) h = (h ^ (u8)*c) * 16777619u;
  for (h &= taken.cap - 1; taken.p[h]; h = (h + 1) & (taken.cap - 1)) if (!strcmp(taken.p[h], s)) return false;
  taken.p[h] = xfmt("%s", s), taken.n++;
  return true;
}

void hard_reserve(Module *m, const char *used) { (void)m, take(used); }

const char *hard_ident(Module *m) {
  static const char set[] = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
  static Module *cur;
  static Rng r;
  char s[8];
  if (m && cur != m) cur = m, rng_seed(&r, m->opt.seed, "identifiers");
  do {
    s[0] = set[rng_below(&r, 52)];
    for (u32 i = 1; i < 7; i++) s[i] = set[rng_below(&r, 62)];
    s[1 + rng_below(&r, 6)] = set[52 + rng_below(&r, 10)], s[7] = 0;
  } while (!take(s));
  return xfmt("%s", s);
}

const char *hard_label(Module *m, const char *id) {
  (void)m;
#ifdef __APPLE__
  return xfmt("__asm__(\"l_%s\")", id);
#else
  return xfmt("__asm__(\".L%s\")", id);
#endif
}

enum { STEP_ADD, STEP_XOR, STEP_MUL, STEP_ROT, STEP_SHIFT, STEP_CHAIN, STEP_KINDS };
typedef struct { u8 kind; u64 k; } Step;
typedef struct { const char *name; Step step[10]; u32 n, combine; u64 stride, cell[2], watch; } Cipher;

static struct {
  Module *m;
  Rng r;
  const char **expr;
  u32 nexpr;
  Cipher cipher[6], bare;
  u32 nciphers;
  const char *chacha;
} str;

static void once_open(Buf *o, const char *state) {
  const char *z = hard_ident(NULL), *w = hard_ident(NULL);
  bprintf(o, "  unsigned %s = 0;\n  if (!__atomic_compare_exchange_n(%s, &%s, 1u, 0, 2, 2))\n"
    "    for (unsigned long %s = 0; %s < 1ul << 22; %s++) if (__atomic_load_n(%s, 2) == 2) return;\n", z, state, z, w, w, w, state);
}

static void once_store(Buf *o, const char *word, const char *value) {
  bprintf(o, "    if (__atomic_load_n(&%s, 0) != %s) __atomic_store_n(&%s, %s, 0);\n", word, value, word, value);
}

static void cipher_new(Module *m, Cipher *c, bool watched) {
  Rng *r = &str.r;
  const char *watch = watched ? hard_watch(m, r, &c->watch) : NULL, *look = watched ? hard_check(m) : NULL;
  const char *p = hard_ident(m), *e = hard_ident(m), *n = hard_ident(m), *k = hard_ident(m), *s = hard_ident(m), *i = hard_ident(m);
  const char *x = hard_ident(m), *c0 = hard_ident(m), *c1 = hard_ident(m);
  Buf *h = &m->head;
  c->name = hard_ident(m), c->n = 7 + rng_below(r, 4), c->combine = rng_below(r, 3);
  c->stride = rng(r) | 1, c->cell[0] = rng(r), c->cell[1] = rng(r) | 1;
  for (u32 j = 0; j < c->n; j++) {
    u8 t = j % 3 == 0 ? STEP_MUL : j % 3 == 1 ? STEP_SHIFT : (u8)rng_below(r, STEP_KINDS);
    c->step[j] = (Step){t, t == STEP_MUL ? rng(r) | 1 : t == STEP_ROT ? 1 + rng_below(r, 63) : t == STEP_SHIFT ? 27 + rng_below(r, 9) : rng(r)};
  }
  bprintf(h, "static volatile unsigned long %s %s = %lluul;\n", c0, hard_label(m, c0), (unsigned long long)c->cell[0]);
  if (c->combine == 2) bprintf(h, "static volatile unsigned long %s %s = %lluul;\n", c1, hard_label(m, c1), (unsigned long long)c->cell[1]);
  bprintf(h, "static __attribute__((noinline)) void %s(unsigned long *, const unsigned long *, unsigned long, unsigned *) %s;\n",
          c->name, hard_label(m, c->name));
  bprintf(h, "static void %s(unsigned long *%s, const unsigned long *%s, unsigned long %s, unsigned *%s) {\n",
          c->name, p, e, n, s);
  once_open(h, s);
  bprintf(h, "  __asm__(\"\" : \"+r\"(%s) : : \"memory\");\n  unsigned long %s = %s[%s] ^ %s;\n", e, k, e, n, c0);
  if (watched) bprintf(h, "  %s(%s), %s ^= %s(%s);\n", look, k, k, watch, k);
  bprintf(h, "  for (unsigned long %s = 0; %s < %s; %s++) {\n    unsigned long %s = %s + %s * %lluul;\n", i, i, n, i, x, k, i, (unsigned long long)c->stride);
  for (u32 j = 0; j < c->n; j++) {
    unsigned long long v = c->step[j].k;
    switch (c->step[j].kind) {
    case STEP_ADD: bprintf(h, "    %s += %lluul;\n", x, v); break;
    case STEP_XOR: bprintf(h, "    %s ^= %lluul;\n", x, v); break;
    case STEP_MUL: bprintf(h, "    %s *= %lluul;\n", x, v); break;
    case STEP_ROT: bprintf(h, "    %s = %s << %llu | %s >> %llu;\n", x, x, v, x, 64 - v); break;
    case STEP_SHIFT: bprintf(h, "    %s ^= %s >> %llu;\n", x, x, v); break;
    default: bprintf(h, "    %s += %s ? %s[%s - 1] : %lluul;\n", x, i, e, i, v);
    }
  }
  bprintf(h, c->combine == 0 ? "    %s = %s[%s] ^ %s;\n" : c->combine == 1 ? "    %s = %s[%s] - %s;\n" : "    %s = (%s[%s] ^ %s) * %s;\n", x, e, i, x, c1);
  once_store(h, xfmt("%s[%s]", p, i), x);
  bprintf(h, "  }\n  __atomic_store_n(%s, 2u, 3);\n}\n", s);
}

static void cipher_run(const Cipher *c, u64 key, const u64 *plain, u64 *out, u32 n) {
  u64 inv = c->cell[1];
  for (int i = 0; i < 5; i++) inv *= 2 - c->cell[1] * inv;
  key ^= c->cell[0] ^ c->watch;
  for (u32 i = 0; i < n; i++) {
    u64 x = key + i * c->stride;
    for (u32 j = 0; j < c->n; j++) {
      u64 v = c->step[j].k;
      switch (c->step[j].kind) {
      case STEP_ADD: x += v; break;
      case STEP_XOR: x ^= v; break;
      case STEP_MUL: x *= v; break;
      case STEP_ROT: x = x << v | x >> (64 - v); break;
      case STEP_SHIFT: x ^= x >> v; break;
      default: x += i ? out[i - 1] : v;
      }
    }
    out[i] = c->combine == 0 ? plain[i] ^ x : c->combine == 1 ? plain[i] + x : (plain[i] * inv) ^ x;
  }
}

static const char *chacha_new(Module *m) {
  Buf *h = &m->head;
  const char *v[] = {hard_ident(m), hard_ident(m), hard_ident(m), hard_ident(m), hard_ident(m), hard_ident(m), hard_ident(m)};
  const char *f = hard_ident(m), *x = v[0], *in = v[1], *i = v[2], *j = v[3], *t = v[4], *q = v[5], *w = v[6], *p = hard_ident(m);
  const char *e = hard_ident(m), *n = hard_ident(m), *k = hard_ident(m), *s = hard_ident(m);
  static const u8 quarter[8][4] = {{0, 4, 8, 12}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 11, 15}, {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}};
  bprintf(h, "static __attribute__((noinline)) void %s(unsigned long *, const unsigned long *, unsigned long, const unsigned *, unsigned *) %s;\n", f, hard_label(m, f));
  bprintf(h, "static void %s(unsigned long *%s, const unsigned long *%s, unsigned long %s, const unsigned *%s, unsigned *%s) {\n", f, p, e, n, k, s);
  once_open(h, s);
  bprintf(h, "  static const unsigned char %s[8][4] = {", q);
  for (u32 a = 0; a < 8; a++) bprintf(h, "{%u, %u, %u, %u}, ", quarter[a][0], quarter[a][1], quarter[a][2], quarter[a][3]);
  bprintf(h, "};\n  for (unsigned long %s = 0; %s < %s; %s += 8) {\n    unsigned %s[16] = {1634760805u, 857760878u, 2036477234u, 1797285236u}, %s[16];\n", i, i, n, i, in, x);
  bprintf(h, "    for (unsigned %s = 0; %s < 8; %s++) %s[4 + %s] = %s[%s];\n    %s[12] = (unsigned)(%s / 8);\n    %s[13] = (unsigned)%s[%s];\n"
             "    %s[14] = (unsigned)(%s[%s] >> 32);\n    %s[15] = (unsigned)%s[%s + 1];\n    __builtin_memcpy(%s, %s, sizeof %s);\n",
          j, j, j, in, j, k, j, in, i, in, e, n, in, e, n, in, e, n, x, in, x);
  bprintf(h, "    for (unsigned %s = 0; %s < 80; %s++) {\n      const unsigned char *%s = %s[%s & 7];\n      unsigned %s;\n", j, j, j, t, q, j, w);
  for (u32 a = 0; a < 4; a++) {
    static const u8 rot[4] = {16, 12, 8, 7};
    u32 d = a & 1 ? 2 : 0, y = a & 1 ? 3 : 1, z = a & 1 ? 1 : 3;
    bprintf(h, "      %s[%s[%u]] += %s[%s[%u]], %s = %s[%s[%u]] ^ %s[%s[%u]], %s[%s[%u]] = %s << %u | %s >> %u;\n",
            x, t, d, x, t, y, w, x, t, z, x, t, d, x, t, z, w, rot[a], w, 32u - rot[a]);
  }
  bprintf(h, "    }\n    for (unsigned %s = 0; %s < 8 && %s + %s < %s; %s++) {\n", j, j, i, j, n, j);
  bprintf(h, "      unsigned long %s = %s[%s + %s] ^ ((unsigned long)(%s[2 * %s + 1] + %s[2 * %s + 1]) << 32 | (%s[2 * %s] + %s[2 * %s]));\n  ",
          t, e, i, j, x, j, in, j, x, j, in, j);
  once_store(h, xfmt("%s[%s + %s]", p, i, j), t);
  bprintf(h, "    }\n  }\n  __atomic_store_n(%s, 2u, 3);\n}\n", s);
  return f;
}

static void chacha_run(const u8 key[32], const u64 nonce[2], const u64 *plain, u64 *out, u32 n) {
  u32 in[16] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574}, x[16];
  memcpy(in + 4, key, 32), in[13] = (u32)nonce[0], in[14] = (u32)(nonce[0] >> 32), in[15] = (u32)nonce[1];
  for (u32 i = 0; i < n; i++) {
    if (i % 8 == 0) in[12] = i / 8, chacha_block(in, x);
    out[i] = plain[i] ^ ((u64)x[i % 8 * 2 + 1] << 32 | x[i % 8 * 2]);
  }
}

static const char **str_slot(Module *m, u32 sym) {
  if (str.m != m) free(str.expr), memset(&str, 0, sizeof str), str.m = m, rng_seed(&str.r, m->opt.seed, "strings");
  if (sym >= str.nexpr) {
    u32 n = str.nexpr;
    str.nexpr = MAX(2 * sym, 64), str.expr = xalloc(str.expr, str.nexpr * sizeof *str.expr);
    memset(str.expr + n, 0, (str.nexpr - n) * sizeof *str.expr);
  }
  return str.expr + sym;
}

static void words(Buf *h, const char *name, const u64 *v, u32 n) {
  bprintf(h, "static const unsigned long %s[%u] %s = {", name, n, hard_label(NULL, name));
  for (u32 i = 0; i < n; i++) bprintf(h, "%lluul%s", (unsigned long long)v[i], i + 1 < n ? "," : "};\n");
}

static const char *str_emit(Module *m, u32 sym, const u8 *key, const char *key_expr) {
  const Sym *y = m->sym.p + sym;
  u32 n = (y->size + 7) / 8 + rng_below(&str.r, 3);
  n += !n;
  u64 *plain = xalloc(NULL, n * sizeof *plain), *code = xalloc(NULL, (n + 2) * sizeof *code);
  const char *enc = hard_ident(m), *buf = hard_ident(m), *state = hard_ident(m), *get = hard_ident(m), *fn;
  Buf k = {0}, *h = &m->head;
  for (u32 i = 0; i < n; i++) plain[i] = rng(&str.r);
  memcpy(plain, y->bytes, y->size);
  if (key) {
    if (!str.chacha) str.chacha = chacha_new(m);
    Seed secret;
    Rng r;
    char *domain = xalloc(NULL, 2 * (size_t)y->size + 24);
    int at = snprintf(domain, 24, "string %u ", sym);
    for (u32 i = 0; i < y->size; i++) at += snprintf(domain + at, 3, "%02x", y->bytes[i]);
    memcpy(secret.b, key, 32), rng_seed(&r, secret, domain), free(domain);
    code[n] = rng(&r), code[n + 1] = (u32)rng(&r);
    chacha_run(key, code + n, plain, code, n);
    fn = str.chacha, bprintf(&k, "%s, ", key_expr), words(h, enc, code, n + 2);
  } else {
    u32 c = rng_below(&str.r, m->opt.small ? 2 : LEN(str.cipher));
    Cipher *with = y->align ? str.cipher + c : &str.bare;
    if (y->align && c >= str.nciphers) with = str.cipher + str.nciphers++;
    if (!with->name) cipher_new(m, with, y->align);
    code[n] = rng(&str.r), cipher_run(with, code[n], plain, code, n);
    fn = with->name, words(h, enc, code, n + 1);
  }
  const char *form = m->opt.small ? "static __attribute__((noinline)) char *" : "static __inline__ char *";
  bprintf(h, "static unsigned long %s[%u] %s;\nstatic unsigned %s %s;\n", buf, n, hard_label(m, buf), state, hard_label(m, state));
  bprintf(h, "%s%s(void) %s;\n%s%s(void) {\n  if (__builtin_expect(__atomic_load_n(&%s, 2) != 2, 0)) %s(%s, %s, %u, %.*s&%s);\n  return (char *)%s;\n}\n",
          form, get, hard_label(m, get), form, get, state, fn, buf, enc, n, (int)k.n, k.p, state, buf);
  free(plain), free(code), free(k.p);
  return xfmt("%s()", get);
}

const char *hard_str(Module *m, u32 sym) {
  const char **e = str_slot(m, sym);
  if (*e) return *e;
  if (m->opt.strings) return *e = str_emit(m, sym, NULL, NULL);
  const Sym *y = m->sym.p + sym;
  const char *id = hard_ident(m);
  bprintf(&m->head, "static _Alignas(8) char %s[] = {", id);
  for (u32 i = 0; i < y->size; i++) bprintf(&m->head, "%d,", (signed char)y->bytes[i]);
  bputs(&m->head, "};\n");
  return *e = id;
}

const char *hard_str_keyed(Module *m, u32 sym, const u8 key[32], const char *key_expr) {
  const char **e = str_slot(m, sym);
  if (!*e) *e = str_emit(m, sym, key, key_expr);
  return *e;
}

static struct { Module *m; const char **slot; u64 *shift; bool *busy; u32 n; } addr;

bool hard_twice(const char *name) {
  static const char *const twice[] = {"setjmp", "_setjmp", "sigsetjmp", "__sigsetjmp", "savectx", "vfork", "getcontext"};
  for (u32 i = 0; i < LEN(twice); i++) if (!strcmp(name, twice[i])) return true;
  return false;
}

const char *hard_address(Module *m, Rng *r, u32 sym) {
  const Sym *y = m->sym.p + sym;
  if (y->kind == SYM_STR || y->kind == SYM_TLS || !strncmp(y->name, "__builtin", 9)) return NULL;
  if (hard_twice(y->name) || !strcmp(y->name, "alloca")) return NULL;
  if (addr.m != m || sym >= addr.n) {
    u32 old = addr.m == m ? addr.n : 0;
    addr.m = m, addr.n = MAX(m->sym.n, sym + 1);
    addr.slot = xalloc(addr.slot, addr.n * sizeof *addr.slot), addr.shift = xalloc(addr.shift, addr.n * sizeof *addr.shift);
    addr.busy = xalloc(addr.busy, addr.n);
    memset(addr.slot + old, 0, (addr.n - old) * sizeof *addr.slot), memset(addr.busy + old, 0, addr.n - old);
  }
  if (addr.busy[sym]) return NULL;
  if (!addr.slot[sym]) {
    const char *id = addr.slot[sym] = hard_ident(m);
    addr.shift[sym] = 4 * (1 + rng_below(r, 4095));
    bprintf(&m->tail, "static volatile unsigned long %s %s = (unsigned long)&%s + %lluul;\n", id, hard_label(m, id), y->name,
            (unsigned long long)addr.shift[sym]);
  }
  Buf o = {0};
  bprintf(&o, "(%s + ", addr.slot[sym]), hard_secret(m, r, -addr.shift[sym], &o), vpush(o, ')'), vpush(o, 0);
  return o.p;
}

static const u8 bits_of[] = {0, 8, 16, 32, 64};
static const char *const utype[] = {"", "unsigned char", "unsigned short", "unsigned", "unsigned long"};
static const char *const stype[] = {"", "signed char", "short", "int", "long"};

static bool telling(u8 ty, u64 v, u32 strength) {
  u32 n = bits_of[ty];
  i64 x = (i64)(v << (64 - n)) >> (64 - n);
  u64 a = x < 0 ? -(u64)x : (u64)x;
  if (a <= (strength > 1 ? 15 : 255)) return false;
  return strength > 1 || ((a & (a - 1)) && (a & (a + 1)));
}

static bool hide_float(Module *m, const Ins *i, const Irc *c, Buf *o) {
  double d;
  float s;
  u32 w = (u32)i->imm;
  if (i->ty == T_F64) memcpy(&d, &i->imm, 8);
  else memcpy(&s, &w, 4), d = (double)s;
  if (d >= -16 && d <= 16 && d * 2 == (double)(int)(d * 2)) return false;
  bprintf(o, "((union { %s a; %s b; }){.a = %s", i->ty == T_F64 ? "unsigned long" : "unsigned", i->ty == T_F64 ? "double" : "float",
          i->ty == T_F64 ? "" : "(unsigned)");
  hard_secret(m, c->rng, i->imm, o), bputs(o, "}.b)");
  return true;
}

static bool divide(Module *m, const Ins *i, u64 d, const char *a, const Irc *c, Buf *o) {
  u32 n = bits_of[i->ty], l = 1;
  bool sign = i->op == OP_SDIV || i->op == OP_SREM, rem = i->op == OP_UREM || i->op == OP_SREM, neg = false;
  if (sign) {
    i64 v = (i64)(d << (64 - n)) >> (64 - n);
    neg = v < 0, d = neg ? -(u64)v : (u64)v;
  }
  if (!(d & (d - 1))) return false;
  while (l < 64 && 1ull << l < d) l++;
  const char *x = hard_ident(m), *q = hard_ident(m), *s = hard_ident(m), *u = hard_ident(m);
  if (sign)
    bprintf(o, "({ unsigned long %s = (unsigned long)(long)(%s)%s, %s = 0 - (%s >> 63), %s = (%s ^ %s) - %s, %s = ", x, stype[i->ty], a, s, x, u, x, s, s, q);
  else bprintf(o, "({ unsigned long %s = %s, %s = %s, %s = ", x, a, u, x, q);
  if (n <= 32) {
    bprintf(o, "(unsigned long)((unsigned __int128)%s * ", u), hard_secret(m, c->rng, ~0ull / d + 1, o), bputs(o, " >> 64); ");
  } else {
    u64 magic = (u64)(((((u128)1 << l) - d) << 64) / d) + 1;
    bprintf(o, "(unsigned long)((unsigned __int128)%s * ", u), hard_secret(m, c->rng, magic, o), bprintf(o, " >> 64); %s = (%s + ((%s - %s) >> 1)) >> %u; ", q, q, u, q, l - 1);
  }
  if (sign) bprintf(o, "%s = (%s ^ %s) - %s; ", q, q, s, s);
  if (rem) bprintf(o, "(%s)(%s - %s * ", utype[i->ty], x, q), hard_secret(m, c->rng, d, o), bputs(o, "); })");
  else bprintf(o, "(%s)%s%s; })", utype[i->ty], neg ? "-" : "", q);
  return true;
}

static u64 keyed_equal(u64 v, u64 k, u64 p, u64 q) {
  v ^= k, v *= p + q * v;
  return v ^ v >> 32;
}

static void equal(Module *m, const char *x, u64 v, bool ne, const Irc *c, Buf *o) {
  u64 k = rng(c->rng), p = rng(c->rng) | 1, q = rng(c->rng) & ~1ull;
  const char *t = hard_ident(m);
  bprintf(o, "({ unsigned long %s = (unsigned long)%s ^ %lluul; %s *= %lluul + %s * %lluul; (unsigned)((%s ^ %s >> 32) %s ", t, x,
          (unsigned long long)k, t, (unsigned long long)p, t, (unsigned long long)q, t, t, ne ? "!=" : "==");
  hard_secret(m, c->rng, keyed_equal(v, k, p, q), o), bputs(o, "); })");
}

static void below(u8 op, u8 ty, const char *a, const char *b, Buf *o) {
  const char *x = hard_ident(NULL), *y = hard_ident(NULL);
  bool sign = op == OP_SLT || op == OP_SLE, flip = op == OP_ULE || op == OP_SLE;
  const char *cast = sign && ty < T_I64 ? xfmt("(long)(%s)", stype[ty]) : "", *top = sign && ty == T_I64 ? " ^ 1ul << 63" : "";
  bprintf(o, "({ unsigned long %s = (unsigned long)%s%s%s, %s = (unsigned long)%s%s%s; ", x, cast, flip ? b : a, top, y, cast, flip ? a : b, top);
  if (ty < T_I64) bprintf(o, "(unsigned)((%s - %s) >> 63)", x, y);
  else bprintf(o, "(unsigned)(((~%s & %s) | (~(%s ^ %s) & (%s - %s))) >> 63)", x, y, x, y, x, y);
  bputs(o, flip ? " ^ 1u; })" : "; })");
}

bool hard_ins(Module *m, Fn *f, u32 value, const Irc *c, Buf *o) {
  const Ins *i = f->ins.p + value, *ia = i->a ? f->ins.p + i->a : NULL, *ib = i->b ? f->ins.p + i->b : NULL;
  const char *a = i->a ? c->name(c->ctx, i->a) : "", *b = i->b ? c->name(c->ctx, i->b) : "";
  u32 s = c->strength;
  bool word = i->ty >= T_I8 && i->ty <= T_I64, from_word = ia && ia->ty >= T_I8 && ia->ty <= T_I64;
  switch (i->op) {
  case OP_CONST:
    if (i->ty == T_F32 || i->ty == T_F64) return hide_float(m, i, c, o);
    if (!word || !telling(i->ty, i->imm, s)) return false;
    bprintf(o, "(%s)", utype[i->ty]), hard_secret(m, c->rng, i->imm, o);
    return true;
  case OP_ADDR: {
    const char *at = s > 2 ? hard_address(m, c->rng, i->sym) : NULL;
    if (!at) return false;
    bprintf(o, "((char *)%s + %lldl)", at, (long long)i->imm);
    return true;
  }
  case OP_UDIV: case OP_SDIV: case OP_UREM: case OP_SREM:
    return word && ib->op == OP_CONST && ib->imm && divide(m, i, ib->imm, a, c, o);
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_AND: case OP_OR: case OP_XOR: case OP_NEG: case OP_NOT:
    if (!word || s < 2 || rng_below(c->rng, s > 2 ? 2 : 4)) return false;
    bprintf(o, "(%s)", utype[i->ty]);
    mba_keyed(m, c->rng, i->op, i->ty == T_I64 ? a : xfmt("(unsigned long)%s", a), i->ty == T_I64 ? b : xfmt("(unsigned long)%s", b), 1, o);
    return true;
  case OP_EQ: case OP_NE: {
    if (s < 2 || !from_word) return false;
    bool right = ib->op == OP_CONST;
    const Ins *k = right ? ib : ia;
    if (k->op != OP_CONST || (!k->imm && rng_below(c->rng, 4))) return false;
    u32 n = bits_of[ia->ty];
    equal(m, right ? a : b, n == 64 ? k->imm : k->imm & ((1ull << n) - 1), i->op == OP_NE, c, o);
    return true;
  }
  case OP_ULT: case OP_ULE: case OP_SLT: case OP_SLE:
    if (s < 3 || !from_word || rng_below(c->rng, 2)) return false;
    below(i->op, ia->ty, a, b, o);
    return true;
  case OP_SELECT: {
    if (s < 3 || !word || rng_below(c->rng, 2)) return false;
    const char *e = c->name(c->ctx, i->c);
    bprintf(o, "(%s)(%s ^ ((%s ^ %s) & (0 - (unsigned long)(%s != 0))))", utype[i->ty], e, b, e, a);
    return true;
  }
  default: return false;
  }
}

void hard_build(Module *m) {
  hard_open(m);
  u32 *heat = xalloc(NULL, (m->fn.n + 1) * sizeof *heat);
  bool *busy = xalloc(NULL, m->sym.n + 1), again = true;
  memset(heat, 0, (m->fn.n + 1) * sizeof *heat), memset(busy, 0, m->sym.n + 1);
  while (again) {
    again = false;
    for (u32 k = 0; k < m->fn.n; k++) {
      const Fn *f = m->fn.p + k;
      for (u32 b = 0; b < f->blk.n; b++)
        for (u32 j = 0; j < f->blk.p[b].ins.n; j++) {
          const Ins *i = f->ins.p + f->blk.p[b].ins.p[j];
          u32 h = MIN(heat[k] + f->blk.p[b].depth + f->blk.p[b].hot, 3);
          if (i->op != OP_CALL && i->op != OP_ADDR) continue;
          const Sym *y = m->sym.p + i->sym;
          if (h && y->kind == SYM_DATA) busy[i->sym] = true;
          if (i->op == OP_CALL && y->fn != NONE && heat[y->fn] < h) heat[y->fn] = h, again = true;
        }
    }
  }
  addr.m = m, addr.n = m->sym.n;
  addr.slot = xalloc(addr.slot, (addr.n + 1) * sizeof *addr.slot), addr.shift = xalloc(addr.shift, (addr.n + 1) * sizeof *addr.shift);
  memset(addr.slot, 0, addr.n * sizeof *addr.slot), free(addr.busy), addr.busy = busy;
  for (u32 k = 0; k < m->fn.n; k++) if (m->fn.p[k].level == L_FAST) irc_hard(m, m->fn.p + k, 3, heat[k]);
  free(heat);
}
