#include "guard.h"
#include "hard.h"
#include "strip.h"

enum { TERMS = 4, FP = 1, FLAVOURS = 4 };
typedef enum { C_INT, C_VEC } Class;
typedef enum {
  N_LIN, N_PICK, N_BIT, N_MUL, N_HIGH, N_SHR, N_LESS, N_SHLV, N_SHRV, N_UDIV, N_SDIV, N_LOAD, N_STORE, N_FMA, N_FDIV,
  N_FCMP, N_CVT, N_VMOV, N_VPICK, N_SYM, N_RAW, N_COPY, N_FILL, N_CALL, N_INNER, N_JMP, N_BR, N_SWITCH, N_RET, N_STOP
} Kind;
typedef enum { E_NONE, E_READ, E_ALL } Effect;

typedef struct { u32 x; u64 c; } Term;
typedef struct { Term t[TERMS]; u32 n; u64 k; } Lin;
typedef struct { u8 cls; bool multi, known; u32 slot, uses; u64 a, b, b2; } Val;
typedef struct { u8 kind, w, effect; bool vol; u32 in, nin, out, nout, ins, sym; u64 c[3]; u32 t[2]; } Node;
typedef struct { VecU n, rd, wr; u32 shape, at, extra; } Group;
typedef struct {
  VecU node;
  Vec(Group) group;
  double freq;
  bool hot, gone;
  u32 flavour, at, words, door;
  u64 key;
} Blk;
typedef struct {
  Fn *f;
  Vec(Val) val;
  Vec(Node) node;
  Vec(Lin) lin;
  Vec(Blk) blk;
  VecU param, ret, first;
  u32 mem, regs, frame, hidden;
  bool on, stub;
} Unit;

#define vend(v) (v).p[(v).n - 1]

static Module *M;
static Rng R;
static Unit *U;
static u32 Cur;

static u64 inverse(u64 a) {
  u64 x = a;
  for (u32 k = 0; k < 6; k++) x *= 2 - a * x;
  return x;
}
static u32 bits_of(u8 ty) { return (const u8[]){0, 8, 16, 32, 64, 128, 32, 64, 64, 0}[ty]; }
static bool is_int(u8 ty) { return (ty >= T_I8 && ty <= T_I64) || ty == T_PTR; }
static u64 mask_of(u32 w) { return w >= 64 ? ~0ull : (1ull << w) - 1; }

static Lin konst(u64 k) { return (Lin){.k = k}; }
static Lin one(u32 x) { return (Lin){.t = {{x, 1}}, .n = 1}; }

static u32 value(Class cls, bool multi) {
  Val v = {.cls = (u8)cls, .multi = multi, .known = multi, .slot = NONE, .a = 1};
  if (multi) v.a = cls == C_INT ? rng(&R) | 1 : 1, v.b = rng(&R), v.b2 = rng(&R);
  vpush(U->val, v);
  return U->val.n - 1;
}
static u32 lins(const Lin *l, u32 n) {
  u32 at = U->lin.n;
  for (u32 k = 0; k < n; k++) vpush(U->lin, l[k]);
  return at;
}
static u32 place(Node n) {
  vpush(U->node, n);
  vpush(U->blk.p[Cur].node, U->node.n - 1);
  return U->node.n - 1;
}
static Lin make(Node n, const Lin *in, u32 nin) {
  n.in = lins(in, nin), n.nin = nin, n.out = value(C_INT, false), n.nout = 1;
  place(n);
  return one(n.out);
}
#define NODE(what, width, ...) make((Node){.kind = what, .w = (u8)(width)}, (const Lin[]){__VA_ARGS__}, LEN(((const Lin[]){__VA_ARGS__})))

static Lin settle(Lin l) { return l.n > 1 || (l.n == 1 && l.t[0].x == FP) ? NODE(N_LIN, 8, l) : l; }

static Lin scale(Lin l, u64 c) {
  u32 n = 0;
  for (u32 k = 0; k < l.n; k++) if (l.t[k].c * c != 0) l.t[n++] = (Term){l.t[k].x, l.t[k].c * c};
  return l.n = n, l.k *= c, l;
}
static Lin plus(Lin l, u64 k) { return l.k += k, l; }
static Lin add_up_to(Lin a, Lin b, u32 max) {
  if (a.n + b.n > max) {
    if (a.n >= b.n) a = settle(a);
    else b = settle(b);
    if (a.n + b.n > max) a = settle(a), b = settle(b);
  }
  for (u32 k = 0; k < b.n; k++) {
    u32 j = 0;
    while (j < a.n && a.t[j].x != b.t[k].x) j++;
    if (j == a.n) a.t[a.n++] = b.t[k];
    else if (!(a.t[j].c += b.t[k].c)) a.t[j] = a.t[--a.n];
  }
  return a.k += b.k, a;
}
static Lin sum(Lin a, Lin b) { return add_up_to(a, b, 3); }
static Lin less(Lin a, Lin b) { return sum(a, scale(b, ~0ull)); }

typedef struct { u32 at, n; } Parts;
static struct {
  Parts *part;
  Vec(Lin) lin;
  bool *exact, *bit, *far;
  Lin *zx, *sx;
  u32 *zb, *sb;
  bool *skip;
  u32 nv;
} L;

static const Ins *ins(u32 v) { return U->f->ins.p + v; }
static Lin part(u32 v, u32 k) { return L.lin.p[L.part[v].at + k]; }
static Lin low(u32 v) { return part(v, 0); }
static void set(u32 v, const Lin *l, u32 n) {
  L.part[v] = (Parts){L.lin.n, n};
  for (u32 k = 0; k < n; k++) vpush(L.lin, l[k]);
}
static void set1(u32 v, Lin l, bool exact) { set(v, &l, 1), L.exact[v] = exact; }

static u32 nat_parts(u32 size, Class *cls) {
  *cls = size > 8 ? C_VEC : C_INT;
  return size > 8 ? (size + 15) / 16 : 1;
}
static u32 shape_of(const Ins *i, Class *cls) {
  *cls = C_INT;
  if (i->ty == T_VOID) return 0;
  if (i->ty == T_NAT) return nat_parts(M->ct.p[i->ct].size, cls);
  return i->ty == T_I128 ? 2 : 1;
}
static u32 part_size(const Ins *i, u32 k) {
  u32 s = ty_size(M, i);
  Class c;
  u32 n = shape_of(i, &c);
  if (i->ty == T_I128) return 8;
  return c == C_VEC && k + 1 == n && s % 16 ? s % 16 : c == C_VEC ? 16 : s;
}

static Lin shift_right(Lin x, u32 n) { return n ? NODE(N_SHR, n, x) : x; }
static Lin zext(u32 v) {
  u32 w = bits_of(ins(v)->ty);
  if (L.exact[v] || w == 64) return low(v);
  if (!low(v).n) return konst(low(v).k & mask_of(w));
  if (L.zb[v] != Cur) L.zx[v] = shift_right(scale(low(v), 1ull << (64 - w)), 64 - w), L.zb[v] = Cur;
  return L.zx[v];
}
static Lin sext(u32 v) {
  u32 w = bits_of(ins(v)->ty);
  if (w == 64 || L.bit[v]) return low(v);
  if (!low(v).n) return konst((u64)((i64)(low(v).k << (64 - w)) >> (64 - w)));
  if (L.sb[v] != Cur) {
    Lin x = plus(scale(low(v), 1ull << (64 - w)), 1ull << 63);
    L.sx[v] = plus(shift_right(x, 64 - w), 0 - (1ull << (w - 1))), L.sb[v] = Cur;
  }
  return L.sx[v];
}
static Lin ordered(u32 v, bool sign) {
  return plus(scale(low(v), 1ull << (64 - bits_of(ins(v)->ty))), sign ? 1ull << 63 : 0);
}
static Lin below(Lin a, Lin b) { return NODE(N_LESS, 8, a, b); }
static Lin zero(Lin d) {
  if (!d.n) return konst(!d.k);
  return below(scale(d, rng(&R) | 1), konst(1));
}
static Lin inverted(Lin t) { return plus(scale(t, ~0ull), 1); }
static Lin truth(u32 v) {
  if (L.bit[v]) return low(v);
  if (ins(v)->ty == T_I128) return inverted(NODE(N_MUL, 8, zero(part(v, 0)), zero(part(v, 1))));
  return inverted(zero(scale(low(v), 1ull << (64 - bits_of(ins(v)->ty)))));
}
static Lin bitwise(u64 both, u64 x, u64 y, Lin a, Lin b) {
  if (!a.n && !b.n) return konst(both * (a.k & b.k) + x * a.k + y * b.k);
  return make((Node){.kind = N_BIT, .c = {both, x, y}}, (const Lin[]){a, b}, 2);
}
static Lin times(Lin a, Lin b) {
  if (!a.n) return scale(b, a.k);
  if (!b.n) return scale(a, b.k);
  return NODE(N_MUL, 8, a, b);
}
static Lin high(Lin a, Lin b) { return NODE(N_HIGH, 8, a, b); }
static Lin choose(Lin t, Lin a, Lin b) { return sum(times(t, less(a, b)), b); }

static Lin compare(u8 op, u32 a, u32 b) {
  u8 ty = ins(a)->ty;
  bool sign = op == OP_SLT || op == OP_SLE;
  if (op == OP_NE) return inverted(compare(OP_EQ, a, b));
  if (op == OP_ULE || op == OP_SLE) return inverted(compare(op == OP_ULE ? OP_ULT : OP_SLT, b, a));
  if (ty == T_I128) {
    Lin eq = zero(less(part(a, 1), part(b, 1)));
    if (op == OP_EQ) return times(eq, zero(less(part(a, 0), part(b, 0))));
    u64 bias = sign ? 1ull << 63 : 0;
    Lin lt = below(plus(part(a, 1), bias), plus(part(b, 1), bias));
    return sum(lt, times(eq, below(part(a, 0), part(b, 0))));
  }
  if (op == OP_EQ) return zero(scale(less(low(a), low(b)), 1ull << (64 - bits_of(ty))));
  return below(ordered(a, sign), ordered(b, sign));
}

static bool con(u32 v, u64 *k) {
  if (!v || !is_int(ins(v)->ty) || low(v).n) return false;
  return *k = low(v).k & mask_of(bits_of(ins(v)->ty)), true;
}

static void raw(u32 v, const Ins *i) {
  u32 *use[24], n = ir_uses(U->f, (Ins *)i, use, LEN(use));
  Lin in[96];
  u32 k = 0;
  if (n > LEN(use)) die("%s: an operation has too many operands", U->f->name);
  for (u32 j = 0; j < n; j++) for (u32 p = 0; p < L.part[*use[j]].n; p++) {
    if (k == LEN(in)) die("%s: an operation has too many operands", U->f->name);
    in[k++] = part(*use[j], p);
  }
  Class cls;
  u32 np = shape_of(i, &cls), first = U->val.n;
  for (u32 p = 0; p < np; p++) value(cls, false);
  Effect e = op_has_effect(i) ? E_ALL : i->op == OP_LOAD || (i->op == OP_NATIVE && i->flags & IF_READS) ? E_READ : E_NONE;
  place((Node){.kind = N_RAW, .in = lins(in, k), .nin = k, .out = first, .nout = np, .ins = v, .effect = (u8)e});
  Lin out[64];
  if (np > LEN(out)) die("%s: a value is too large", U->f->name);
  for (u32 p = 0; p < np; p++) out[p] = one(first + p);
  set(v, out, np), L.exact[v] = is_int(i->ty);
}

static void load_parts(u32 v, const Ins *i) {
  Class cls;
  u32 np = shape_of(i, &cls);
  Lin out[64], at = low(i->a);
  if (np > LEN(out)) die("%s: a value is too large", U->f->name);
  for (u32 k = 0; k < np; k++) {
    Node n = {.kind = N_LOAD, .w = (u8)part_size(i, k), .effect = E_READ, .vol = i->flags & IF_VOLATILE};
    if (n.vol) n.effect = E_ALL;
    Lin from = plus(at, k * (cls == C_VEC ? 16 : 8));
    n.in = lins(&from, 1), n.nin = 1, n.out = value(cls, false), n.nout = 1, n.c[0] = cls;
    place(n), out[k] = one(n.out);
  }
  set(v, out, np), L.exact[v] = true;
}
static void store_part(Lin at, Lin v, u32 size, Class cls, bool vol) {
  Lin in[] = {at, v};
  place((Node){.kind = N_STORE, .w = (u8)size, .effect = E_ALL, .vol = vol, .in = lins(in, 2), .nin = 2, .c = {cls}});
}
static void move_bytes(Lin to, Lin from, u64 size) {
  for (u64 at = 0; at < size;) {
    u32 w = 16;
    while (w > size - at) w /= 2;
    Class cls = w == 16 ? C_VEC : C_INT;
    Lin src = plus(from, at);
    Node n = {.kind = N_LOAD, .w = (u8)w, .effect = E_READ, .in = lins(&src, 1), .nin = 1, .nout = 1, .c = {cls}};
    n.out = value(cls, false), place(n);
    store_part(plus(to, at), one(n.out), w, cls, false), at += w;
  }
}
static void effect(Kind kind, const Lin *in, u32 n) {
  place((Node){.kind = (u8)kind, .effect = E_ALL, .in = lins(in, n), .nin = n});
}
static void copy_memory(Lin to, Lin from, u64 size) {
  if (size <= 64) move_bytes(to, from, size);
  else effect(N_COPY, (const Lin[]){to, from, konst(size)}, 3);
}

static u64 float_bits(u8 ty, double d) {
  float s = (float)d;
  u32 w;
  u64 x;
  memcpy(&w, &s, 4), memcpy(&x, &d, 8);
  return ty == T_F32 ? w : x;
}
static Lin fused(u8 ty, Lin x, Lin y, Lin z) { return NODE(N_FMA, ty == T_F32 ? 4 : 8, x, y, z); }

static void divide(u32 v, const Ins *i) {
  bool sign = i->op == OP_SDIV || i->op == OP_SREM, rem = i->op == OP_UREM || i->op == OP_SREM;
  u32 w = bits_of(i->ty);
  u64 k;
  Lin x = sign ? sext(i->a) : zext(i->a), y = sign ? sext(i->b) : zext(i->b), q;
  bool fixed = w < 64 && con(i->b, &k) && k > 1 && k < 1ull << (w - 1);
  if (fixed && !sign && k & (k - 1)) q = high(x, konst(~0ull / k + 1));
  else if (fixed && !sign) q = shift_right(x, (u32)__builtin_ctzll(k));
  else if (fixed) {
    u64 bias = ((1ull << 31) / k + 1) * k;
    Lin up = sum(plus(x, bias), scale(shift_right(x, 63), k - 1));
    q = k & (k - 1) ? high(up, konst(~0ull / k + 1)) : shift_right(settle(up), (u32)__builtin_ctzll(k));
    q = plus(q, 0 - bias / k);
  } else q = NODE(sign ? N_SDIV : N_UDIV, 8, x, y);
  set1(v, rem ? less(x, times(q, y)) : q, !sign);
}

static void shift(u32 v, const Ins *i) {
  u32 w = bits_of(i->ty);
  u64 n;
  if (!con(i->b, &n)) {
    Lin by = low(i->b);
    if (i->op == OP_SHL) set1(v, NODE(N_SHLV, 8, low(i->a), by), false);
    else if (i->op == OP_LSHR) set1(v, NODE(N_SHRV, 8, zext(i->a), by), true);
    else {
      Lin x = NODE(N_SHRV, 8, plus(sext(i->a), 1ull << 63), by), y = NODE(N_SHRV, 8, konst(1ull << 63), by);
      set1(v, less(x, y), false);
    }
    return;
  }
  n &= 63;
  if (i->op == OP_SHL) set1(v, scale(low(i->a), 1ull << n), false);
  else if (!n) set1(v, low(i->a), L.exact[i->a]);
  else if (i->op == OP_LSHR) {
    Lin x = L.exact[i->a] ? low(i->a) : scale(low(i->a), 1ull << (64 - w));
    set1(v, shift_right(x, (u32)n + (L.exact[i->a] ? 0 : 64 - w)), true);
  } else {
    u32 by = 64 - w + (u32)n;
    set1(v, plus(shift_right(ordered(i->a, true), by), 0 - (1ull << (63 - by))), false);
  }
}

static bool wide(u32 v, const Ins *i) {
  Lin al = i->a ? part(i->a, 0) : konst(0), ah = i->a && L.part[i->a].n > 1 ? part(i->a, 1) : konst(0);
  Lin bl = i->b ? part(i->b, 0) : konst(0), bh = i->b && L.part[i->b].n > 1 ? part(i->b, 1) : konst(0), r[2];
  u64 n;
  switch (i->op) {
  case OP_ADD: r[0] = settle(sum(al, bl)), r[1] = sum(sum(ah, bh), below(r[0], al)); break;
  case OP_SUB: r[0] = settle(less(al, bl)), r[1] = less(less(ah, bh), below(al, bl)); break;
  case OP_NEG: r[0] = scale(al, ~0ull), r[1] = plus(sum(scale(ah, ~0ull), zero(al)), ~0ull); break;
  case OP_NOT: r[0] = plus(scale(al, ~0ull), ~0ull), r[1] = plus(scale(ah, ~0ull), ~0ull); break;
  case OP_AND: r[0] = bitwise(1, 0, 0, al, bl), r[1] = bitwise(1, 0, 0, ah, bh); break;
  case OP_OR: r[0] = bitwise(~0ull, 1, 1, al, bl), r[1] = bitwise(~0ull, 1, 1, ah, bh); break;
  case OP_XOR: r[0] = bitwise(-2ull, 1, 1, al, bl), r[1] = bitwise(-2ull, 1, 1, ah, bh); break;
  case OP_MUL: r[0] = times(al, bl), r[1] = sum(high(al, bl), sum(times(al, bh), times(ah, bl))); break;
  case OP_ZEXT: r[0] = zext(i->a), r[1] = konst(0); break;
  case OP_SEXT: r[0] = settle(sext(i->a)), r[1] = scale(shift_right(r[0], 63), ~0ull); break;
  case OP_COPY: r[0] = al, r[1] = ah; break;
  case OP_CONST: r[0] = konst(i->imm), r[1] = konst(i->hi); break;
  case OP_SELECT: {
    Lin t = truth(i->a);
    for (u32 k = 0; k < 2; k++) r[k] = choose(t, part(i->b, k), part(i->c, k));
    break;
  }
  case OP_SHL: case OP_LSHR: case OP_ASHR:
    if (!low(i->b).n) n = low(i->b).k & 127;
    else return false;
    if (!n) r[0] = al, r[1] = ah;
    else if (i->op == OP_SHL && n < 64) r[0] = scale(al, 1ull << n), r[1] = sum(scale(ah, 1ull << n), shift_right(al, 64 - (u32)n));
    else if (i->op == OP_SHL) r[0] = konst(0), r[1] = scale(al, 1ull << (n - 64));
    else if (i->op == OP_LSHR && n < 64) r[0] = sum(shift_right(al, (u32)n), scale(ah, 1ull << (64 - n))), r[1] = shift_right(ah, (u32)n);
    else if (i->op == OP_LSHR) r[0] = shift_right(ah, (u32)n - 64), r[1] = konst(0);
    else {
      Lin s = plus(ah, 1ull << 63);
      Lin fill = scale(shift_right(ah, 63), ~0ull);
      if (n < 64) r[0] = sum(shift_right(al, (u32)n), scale(ah, 1ull << (64 - n))), r[1] = plus(shift_right(s, (u32)n), 0 - (1ull << (63 - n)));
      else r[0] = n == 64 ? ah : plus(shift_right(s, (u32)n - 64), 0 - (1ull << (127 - n))), r[1] = fill;
    }
    break;
  default: return false;
  }
  set(v, r, 2);
  return true;
}

static void lower(u32 v) {
  const Ins *i = ins(v);
  if (L.part[v].n) return;
  if (i->ty == T_I128 && i->op != OP_LOAD && i->op != OP_CALL && i->op != OP_ICALL) {
    if (!wide(v, i)) raw(v, i);
    return;
  }
  bool ea = i->a && L.exact[i->a], eb = i->b && L.exact[i->b];
  u64 k;
  switch (i->op) {
  case OP_NOP: break;
  case OP_CONST: set1(v, konst(is_int(i->ty) ? i->imm & mask_of(bits_of(i->ty)) : i->imm), true); break;
  case OP_SLOT: {
    u32 al = MIN(MAX(i->align, 1), 16);
    U->mem = (u32)((U->mem + i->imm + al - 1) & ~(u64)(al - 1));
    if (i->align > 16) {
      U->mem = (U->mem + i->align + 15) & ~15u;
      set1(v, bitwise(1, 0, 0, plus(one(FP), (u64)i->align - 1 - U->mem), konst(0 - (u64)i->align)), true);
    } else U->mem = (U->mem + 15) & ~15u, set1(v, plus(one(FP), 0 - (u64)U->mem), true);
    break;
  }
  case OP_ADDR: {
    const Sym *y = M->sym.p + i->sym;
    if (y->kind == SYM_STR || y->kind == SYM_TLS || !strncmp(y->name, "__builtin", 9)) { raw(v, i); break; }
    Lin x = make((Node){.kind = N_SYM, .sym = i->sym}, NULL, 0);
    set1(v, plus(x, i->imm), true);
    break;
  }
  case OP_COPY: {
    Lin c[64];
    for (u32 p = 0; p < L.part[i->a].n; p++) c[p] = part(i->a, p);
    set(v, c, L.part[i->a].n), L.exact[v] = ea, L.bit[v] = L.bit[i->a];
    break;
  }
  case OP_ADD: case OP_PADD:
    set1(v, sum(low(i->a), low(i->b)), false); break;
  case OP_SUB: set1(v, less(low(i->a), low(i->b)), false); break;
  case OP_NEG: set1(v, scale(low(i->a), ~0ull), false); break;
  case OP_NOT: set1(v, plus(scale(low(i->a), ~0ull), ~0ull), false); break;
  case OP_MUL: set1(v, times(low(i->a), low(i->b)), false); break;
  case OP_UDIV: case OP_SDIV: case OP_UREM: case OP_SREM: divide(v, i); break;
  case OP_AND: set1(v, bitwise(1, 0, 0, low(i->a), low(i->b)), ea || eb), L.bit[v] = L.bit[i->a] || L.bit[i->b]; break;
  case OP_OR: set1(v, bitwise(~0ull, 1, 1, low(i->a), low(i->b)), ea && eb), L.bit[v] = L.bit[i->a] && L.bit[i->b]; break;
  case OP_XOR: set1(v, bitwise(-2ull, 1, 1, low(i->a), low(i->b)), ea && eb), L.bit[v] = L.bit[i->a] && L.bit[i->b]; break;
  case OP_SHL: case OP_LSHR: case OP_ASHR: shift(v, i); break;
  case OP_EQ: case OP_NE: case OP_ULT: case OP_ULE: case OP_SLT: case OP_SLE:
    set1(v, compare(i->op, i->a, i->b), true), L.bit[v] = true; break;
  case OP_SELECT: {
    Lin t = truth(i->a), r[64];
    Class cls;
    u32 np = shape_of(i, &cls);
    for (u32 p = 0; p < np; p++) {
      if (cls == C_INT) { r[p] = choose(t, part(i->b, p), part(i->c, p)); continue; }
      Lin in[] = {t, part(i->b, p), part(i->c, p)};
      u32 x = value(C_VEC, false);
      place((Node){.kind = N_VPICK, .in = lins(in, 3), .nin = 3, .out = x, .nout = 1}), r[p] = one(x);
    }
    set(v, r, np), L.exact[v] = eb && L.exact[i->c], L.bit[v] = L.bit[i->b] && L.bit[i->c];
    break;
  }
  case OP_TRUNC: set1(v, low(i->a), false);
    if (!low(v).n) set1(v, konst(low(v).k & mask_of(bits_of(i->ty))), true);
    break;
  case OP_ZEXT: set1(v, zext(i->a), true), L.bit[v] = L.bit[i->a]; break;
  case OP_SEXT: set1(v, sext(i->a), L.bit[i->a]), L.bit[v] = L.bit[i->a]; break;
  case OP_P2I: set1(v, low(i->a), bits_of(i->ty) == 64); break;
  case OP_I2P: set1(v, ins(i->a)->ty == T_I128 ? low(i->a) : zext(i->a), true); break;
  case OP_FADD: set1(v, fused(i->ty, low(i->a), konst(float_bits(i->ty, 1)), low(i->b)), true); break;
  case OP_FSUB: set1(v, fused(i->ty, low(i->b), konst(float_bits(i->ty, -1)), low(i->a)), true); break;
  case OP_FMUL: set1(v, fused(i->ty, low(i->a), low(i->b), konst(float_bits(i->ty, -0.0))), true); break;
  case OP_FDIV: set1(v, NODE(N_FDIV, i->ty == T_F32 ? 4 : 8, low(i->a), low(i->b)), true); break;
  case OP_FNEG: set1(v, plus(low(i->a), i->ty == T_F32 ? 1ull << 31 : 1ull << 63), true); break;
  case OP_FEQ: case OP_FNE: case OP_FLT: case OP_FLE: {
    Node n = {.kind = N_FCMP, .w = ins(i->a)->ty == T_F32 ? 4 : 8};
    n.c[0] = i->op == OP_FLT || i->op == OP_FLE, n.c[1] = i->op != OP_FLT;
    Lin t = make(n, (const Lin[]){low(i->a), low(i->b)}, 2);
    set1(v, i->op == OP_FNE ? inverted(t) : t, true), L.bit[v] = true;
    break;
  }
  case OP_S2F: case OP_U2F:
    if (ins(i->a)->ty == T_I128) raw(v, i);
    else set1(v, NODE(N_CVT, (i->op == OP_U2F) + 2 * (i->ty == T_F32), i->op == OP_S2F ? sext(i->a) : zext(i->a)), true);
    break;
  case OP_F2S: case OP_F2U:
    k = bits_of(i->ty) == 64;
    set1(v, NODE(N_CVT, 4 + (i->op == OP_F2U) + 2 * (ins(i->a)->ty == T_F32) + 4 * k, low(i->a)), false);
    break;
  case OP_F2F:
    if (ins(i->a)->ty == i->ty) set1(v, low(i->a), true);
    else set1(v, NODE(N_CVT, i->ty == T_F32 ? 12 : 13, low(i->a)), true);
    break;
  case OP_BITCAST: {
    Class x, y;
    u32 nx = shape_of(ins(i->a), &x), ny = shape_of(i, &y);
    Lin c[64];
    if (nx != ny || x != y) { raw(v, i); break; }
    for (u32 p = 0; p < nx; p++) c[p] = part(i->a, p);
    set(v, c, nx);
    break;
  }
  case OP_LOAD:
    if (i->flags & IF_VOLATILE && (i->ty == T_NAT || i->ty == T_I128)) raw(v, i);
    else load_parts(v, i);
    break;
  case OP_STORE: {
    const Ins *b = ins(i->b);
    Class cls;
    u32 np = shape_of(b, &cls);
    if (i->flags & IF_VOLATILE && (b->ty == T_NAT || b->ty == T_I128)) { raw(v, i); break; }
    for (u32 p = 0; p < np; p++)
      store_part(plus(low(i->a), p * (cls == C_VEC ? 16 : 8)), part(i->b, p), part_size(b, p), cls, i->flags & IF_VOLATILE);
    break;
  }
  case OP_MCOPY:
    if (i->flags & IF_VOLATILE) raw(v, i);
    else copy_memory(low(i->a), low(i->b), i->imm);
    break;
  case OP_MSET:
    if (i->flags & IF_VOLATILE) raw(v, i);
    else if (i->imm > 64) effect(N_FILL, (const Lin[]){low(i->a), konst((u8)i->hi), konst(i->imm)}, 3);
    else for (u64 at = 0; at < i->imm;) {
      u32 w = 8;
      while (w > i->imm - at) w /= 2;
      store_part(plus(low(i->a), at), konst((u8)i->hi * 0x0101010101010101ull), w, C_INT, false), at += w;
    }
    break;
  case OP_CALL: case OP_ICALL: {
    static const char *const twice[] = {"setjmp", "_setjmp", "sigsetjmp", "__sigsetjmp", "savectx", "vfork", "getcontext"};
    const Sym *y = i->op == OP_CALL ? M->sym.p + i->sym : NULL;
    if (y) for (u32 q = 0; q < LEN(twice); q++)
      if (!strcmp(y->name, twice[q])) die("%s: %s cannot be virtualized", U->f->name, y->name);
    if (y && !strncmp(y->name, "__builtin", 9)) { raw(v, i); break; }
    const Sig *g = M->sig.p + i->sig;
    Lin in[64], out[64];
    u32 n = 0;
    bool inner = y && y->fn != NONE && M->fn.p[y->fn].level >= L_BALANCED && !g->variadic;
    if (!inner) in[n++] = y ? make((Node){.kind = N_SYM, .sym = i->sym}, NULL, 0) : low(i->a);
    for (u32 q = 0; q < i->nlist; q++) {
      u32 a = U->f->pool.p[i->list + q];
      if (inner && g->arg[q].agg) {
        const Ctype *t = M->ct.p + g->arg[q].ct;
        U->mem = (U->mem + t->size + 15) & ~15u;
        Lin to = plus(one(FP), 0 - (u64)U->mem);
        copy_memory(to, low(a), t->size), in[n++] = settle(to);
        continue;
      }
      for (u32 p = 0; p < L.part[a].n; p++) {
        if (n + 2 > LEN(in)) die("%s: a call has too many arguments", U->f->name);
        Lin x = part(a, p);
        in[n++] = inner ? settle(x) : x;
      }
    }
    if (g->ret.agg) in[n++] = inner ? settle(low(i->c)) : low(i->c);
    Class cls;
    u32 np = shape_of(i, &cls), first = U->val.n;
    for (u32 p = 0; p < np; p++) value(cls, false), out[p] = one(first + p);
    place((Node){.kind = inner ? N_INNER : N_CALL, .in = lins(in, n), .nin = n, .out = first, .nout = np, .ins = v,
      .sym = inner ? y->fn : 0, .effect = E_ALL});
    set(v, out, np), L.exact[v] = is_int(i->ty) && !inner;
    break;
  }
  default: raw(v, i);
  }
}

static void arrive(u32 from, u32 to, const Lin *when) {
  Fn *f = U->f;
  Block *b = f->blk.p + to;
  for (u32 k = 0; k < b->ins.n; k++) {
    const Ins *i = ins(b->ins.p[k]);
    if (i->op != OP_PHI) break;
    u32 j = 0;
    while (f->pool.p[i->list + j] != from) j += 2;
    u32 src = f->pool.p[i->list + j + 1];
    for (u32 p = 0; p < L.part[b->ins.p[k]].n; p++) {
      u32 x = part(b->ins.p[k], p).t[0].x;
      Lin in[] = {part(src, p), when ? *when : konst(0), one(x)};
      if (in[0].n == 1 && in[0].t[0].x == x && in[0].t[0].c == 1 && !in[0].k) continue;
      bool vec = U->val.p[x].cls == C_VEC;
      if (vec && when) in[2] = in[0], in[0] = in[1], in[1] = in[2], in[2] = one(x);
      place((Node){.kind = vec ? when ? N_VPICK : N_VMOV : when ? N_PICK : N_LIN, .in = lins(in, when ? 3 : 1),
        .nin = when ? 3 : 1, .out = x, .nout = 1});
    }
  }
}

static void finish_block(u32 b, u32 v, const u32 *alias) {
  Fn *f = U->f;
  const Ins *i = ins(v);
  Node n = {.kind = N_JMP, .effect = E_ALL, .t = {alias[i->t[0]], NONE}};
  Lin in[1];
  switch (i->op) {
  case OP_JMP:
    if (alias[b] == b) arrive(b, i->t[0], NULL);
    break;
  case OP_BR: {
    Lin t = truth(i->a);
    for (u32 k = 0; k < 2; k++) if (alias[i->t[k]] != i->t[k]) {
      Lin when = k ? inverted(t) : t;
      arrive(i->t[k], alias[i->t[k]], &when);
    }
    n.t[1] = alias[i->t[1]];
    if (t.n == 1 && t.t[0].c == ~0ull && t.k == 1) t = one(t.t[0].x), n.t[0] = alias[i->t[1]], n.t[1] = alias[i->t[0]];
    if (n.t[0] == n.t[1]) { n.t[1] = NONE; break; }
    if (!t.n) { n.t[0] = n.t[t.k ? 0 : 1], n.t[1] = NONE; break; }
    n.kind = N_BR, in[0] = t, n.in = lins(in, 1), n.nin = 1;
    break;
  }
  case OP_SWITCH:
    in[0] = zext(i->a), n.kind = N_SWITCH, n.in = lins(in, 1), n.nin = 1, n.ins = v;
    break;
  case OP_RET: {
    const Sig *g = M->sig.p + f->sig;
    if (i->a && g->ret.agg) copy_memory(one(U->hidden), low(i->a), M->ct.p[g->ret.ct].size);
    else if (i->a) for (u32 p = 0; p < U->ret.n; p++) {
      Lin x = part(i->a, p);
      place((Node){.kind = U->val.p[U->ret.p[p]].cls == C_VEC ? N_VMOV : N_LIN, .in = lins(&x, 1), .nin = 1,
        .out = U->ret.p[p], .nout = 1});
    }
    n.kind = N_RET;
    break;
  }
  default: n.kind = N_STOP;
  }
  place(n);
}

static void order_blocks(Fn *f, VecU *out) {
  u8 *seen = xalloc(NULL, f->blk.n);
  VecU stack = {0};
  memset(seen, 0, f->blk.n), vpush(stack, 0), seen[0] = 1;
  while (stack.n) {
    u32 b = stack.p[stack.n - 1];
    const u32 *s;
    u32 n = ir_succ(f, b, &s), k = 0;
    while (k < n && seen[s[k]]) k++;
    if (k < n) seen[s[k]] = 1, vpush(stack, s[k]);
    else vpush(*out, b), stack.n--;
  }
  for (u32 a = 0, z = out->n; a + 1 < z; a++, z--) {
    u32 t = out->p[a];
    out->p[a] = out->p[z - 1], out->p[z - 1] = t;
  }
  free(seen), free(stack.p);
}

static void prepare(Unit *u) {
  Fn *f = u->f;
  const Sig *g = M->sig.p + f->sig;
  U = u;
  vpush(u->val, ((Val){0})), vpush(u->val, ((Val){.a = 1, .known = true, .slot = NONE}));
  for (u32 k = 0; k < g->narg; k++) {
    Class cls = C_INT;
    const Slot *s = g->arg + k;
    u32 n = s->agg ? 1 : s->ty == T_NAT ? nat_parts(M->ct.p[s->ct].size, &cls) : s->ty == T_I128 ? 2 : 1;
    vpush(u->first, u->param.n);
    for (u32 p = 0; p < n; p++) vpush(u->param, value(cls, true));
  }
  if (g->ret.agg) u->hidden = value(C_INT, true), vpush(u->param, u->hidden);
  else if (g->ret.ty) {
    Class cls = C_INT;
    u32 n = g->ret.ty == T_NAT ? nat_parts(M->ct.p[g->ret.ct].size, &cls) : g->ret.ty == T_I128 ? 2 : 1;
    for (u32 p = 0; p < n; p++) vpush(u->ret, value(cls, true));
  }
}

static void note_far(Fn *f) {
  u32 *home = xalloc(NULL, f->ins.n * sizeof *home);
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) home[f->blk.p[b].ins.p[k]] = b;
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
    Ins *i = f->ins.p + f->blk.p[b].ins.p[k];
    if (i->op == OP_PHI) {
      for (u32 j = 0; j < i->nlist; j += 2) {
        u32 v = f->pool.p[i->list + j + 1];
        if (home[v] != f->pool.p[i->list + j]) L.far[v] = true;
      }
      continue;
    }
    u32 *use[64], n = ir_uses(f, i, use, LEN(use));
    for (u32 j = 0; j < MIN(n, LEN(use)); j++) if (home[*use[j]] != b) L.far[*use[j]] = true;
  }
  free(home);
}

static void lower_unit(Unit *u) {
  Fn *f = u->f;
  U = u, ir_preds(f);
  u32 nv = f->ins.n, nb = f->blk.n;
#define FRESH(p, n) (p = xalloc(NULL, ((n) + 1) * sizeof *(p)), memset(p, 0, ((n) + 1) * sizeof *(p)))
  FRESH(L.part, nv), FRESH(L.exact, nv), FRESH(L.bit, nv), FRESH(L.far, nv), FRESH(L.zx, nv), FRESH(L.sx, nv);
  FRESH(L.zb, nv), FRESH(L.sb, nv), L.lin.n = 0;
  for (u32 v = 0; v < nv; v++) L.zb[v] = L.sb[v] = NONE;
  note_far(f);
  Loops ls = {0};
  opt_loops(M, f, &ls);
  bool given = false;
  for (u32 b = 0; b < nb; b++) given |= f->blk.p[b].freq > 0;
  for (u32 b = 0; b < nb; b++) {
    double q = given ? f->blk.p[b].freq : 1;
    if (!given) for (u32 d = 0; d < f->blk.p[b].depth && d < 6; d++) q *= 8;
    vpush(u->blk, ((Blk){.freq = q, .hot = f->blk.p[b].depth > 0 && q >= 8, .key = rng(&R), .flavour = rng_below(&R, FLAVOURS)}));
    if (vend(u->blk).hot) vend(u->blk).flavour = 0;
  }
  u32 *alias = xalloc(NULL, nb * sizeof *alias);
  for (u32 b = 0; b < nb; b++) alias[b] = b;
  for (u32 b = 1; b < nb; b++) {
    Block *q = f->blk.p + b;
    const Ins *t = ins(q->ins.p[q->ins.n - 1]);
    if (q->ins.n != 1 || t->op != OP_JMP || q->pred.n != 1 || !u->blk.p[b].hot) continue;
    Block *p = f->blk.p + q->pred.p[0];
    const Ins *e = ins(p->ins.p[p->ins.n - 1]);
    if (e->op != OP_BR || e->t[0] == e->t[1] || alias[e->t[0] == b ? e->t[1] : e->t[0]] != (e->t[0] == b ? e->t[1] : e->t[0])) continue;
    bool back = false;
    for (u32 k = 0; k < ls.n; k++) if (ls.p[k].head == t->t[0])
      for (u32 j = 0; j < ls.p[k].blk.n; j++) back |= ls.p[k].blk.p[j] == b;
    if (back) alias[b] = t->t[0], u->blk.p[b].gone = true;
  }
  for (u32 b = 0; b < nb; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
    u32 v = f->blk.p[b].ins.p[k];
    const Ins *i = ins(v);
    Lin l[64];
    if (i->op == OP_PHI) {
      Class cls;
      u32 n = shape_of(i, &cls);
      if (n > LEN(l)) die("%s: a value is too large", f->name);
      for (u32 p = 0; p < n; p++) l[p] = one(value(cls, true));
      set(v, l, n);
    } else if (i->op == OP_PARAM) {
      u32 at = u->first.p[i->imm], end = i->imm + 1 < u->first.n ? u->first.p[i->imm + 1] : u->param.n - (u->hidden != 0);
      for (u32 p = at; p < end; p++) l[p - at] = one(u->param.p[p]);
      set(v, l, end - at);
    }
  }
  VecU order = {0};
  order_blocks(f, &order);
  for (u32 k = 0; k < order.n; k++) {
    u32 b = Cur = order.p[k];
    Block *q = f->blk.p + b;
    if (alias[b] != b) continue;
    for (u32 j = 0; j + 1 < q->ins.n; j++) {
      u32 v = q->ins.p[j];
      lower(v);
      if (L.far[v]) for (u32 p = 0; p < L.part[v].n; p++) {
        Lin *l = L.lin.p + L.part[v].at + p, was = *l;
        if (was.n > 1) was = settle(was), L.lin.p[L.part[v].at + p] = was;
      }
    }
    finish_block(b, q->ins.p[q->ins.n - 1], alias);
  }
  for (u32 b = 0; b < nb; b++) if (!u->blk.p[b].node.n) u->blk.p[b].gone = true;
  for (u32 k = 0; k < ls.n; k++) free(ls.p[k].blk.p);
  free(ls.p), free(order.p), free(alias);
  free(L.part), free(L.exact), free(L.bit), free(L.far), free(L.zx), free(L.sx), free(L.zb), free(L.sb);
}

typedef enum {
  D_COEF, D_CONST, D_FACTOR, D_SHIFT, D_RAW, D_IMM, D_VIN, D_VOUT, D_VMOVE, D_SYMOUT, D_SYMKEY, D_NEXT, D_EDGE, D_LAND,
  D_FAR, D_CHECK, D_MEMORY, D_INNER, D_SALT, D_SLOT, D_SYMBOL, D_SMALL, D_LIVE
} Fill;
typedef struct { u8 kind, lane; bool free, idx; u32 x, y, at; u64 c; Lin l; } Desc;
typedef struct {
  Buf text;
  u32 phase, words, fields, stored, id, sym, count, bytes, k;
  double heat;
  bool last, entry, banned;
  u8 *bare, *rot;
  u32 *pos;
  u64 step, seed;
  const char *name;
} Shape;
typedef struct { u32 *slot; u32 n; } Map;

static struct {
  Vec(Shape) shape;
  Map map;
  Vec(Desc) d;
  Buf t, end;
  u32 words, fields, locals, temps;
  u32 *local, *inside;
  u8 *mark;
  Vec(u32) touched;
  VecU rd, wr, made;
  u32 blk;
  Group *g;
  u32 stop;
} G;

static u64 text_hash(const char *s, u32 n, u32 phase) {
  u64 h = phase * 0x9e3779b97f4a7c15ull + 1;
  for (u32 k = 0; k < n; k++) h = (h ^ (u8)s[k]) * 0x100000001b3ull, h ^= h >> 29;
  return h;
}
static u8 word_mode(const Desc *d) { return !d->free ? 0 : d->kind == D_FACTOR ? 2 : 1; }
static bool same_layout(const Shape *s) {
  if (s->words != G.words || s->fields != G.fields) return false;
  for (u32 k = 0; k < G.d.n; k++) {
    const Desc *d = G.d.p + k;
    if (!d->idx && d->kind != D_RAW && s->bare[d->at] != word_mode(d)) return false;
  }
  return true;
}
static u32 *shape_slot(const Buf *t, u32 phase) {
  if (G.shape.n * 2 >= G.map.n) {
    u32 n = MAX(G.map.n * 2, 1024);
    free(G.map.slot), G.map.slot = xalloc(NULL, n * sizeof *G.map.slot), G.map.n = n;
    memset(G.map.slot, 0, n * sizeof *G.map.slot);
    for (u32 k = 0; k < G.shape.n; k++) {
      u32 j = (u32)text_hash(G.shape.p[k].text.p, G.shape.p[k].text.n, G.shape.p[k].phase) & (n - 1);
      while (G.map.slot[j]) j = (j + 1) & (n - 1);
      G.map.slot[j] = k + 1;
    }
  }
  u32 j = (u32)text_hash(t->p, t->n, phase) & (G.map.n - 1);
  for (; G.map.slot[j]; j = (j + 1) & (G.map.n - 1)) {
    const Shape *s = G.shape.p + G.map.slot[j] - 1;
    if (s->phase == phase && s->text.n == t->n && !memcmp(s->text.p, t->p, t->n) && same_layout(s)) break;
  }
  return G.map.slot + j;
}

static void desc(Desc d) { vpush(G.d, d); }
static u32 word(Desc d) { return d.at = G.words++, desc(d), d.at; }
static u32 field(Desc d) { return d.idx = true, d.at = G.fields++, desc(d), d.at; }
static void put_word(Buf *o, Desc d) { u32 k = word(d); bprintf(o, "\1w%u\2", k); }
static void put_field(Buf *o, Desc d) { u32 k = field(d); bprintf(o, "\1i%u\2", k); }

static Val *val(u32 x) { return U->val.p + x; }
static bool here(u32 x) { return G.inside[x] != 0; }

static u32 load_slot(u32 x) {
  if (!G.local[x]) {
    G.local[x] = ++G.locals, vpush(G.touched, x), vpush(G.rd, x);
    bool vec = val(x)->cls == C_VEC;
    bprintf(&G.t, vec ? "const \1V\2 \1v%u\2 = *(const \1V\2 *)(\1R\2 + " : "const \1U\2 \1v%u\2 = \1R\2[", G.locals);
    put_field(&G.t, (Desc){.kind = D_SLOT, .x = x});
    bputs(&G.t, vec ? ");\n" : "];\n");
  }
  return G.local[x];
}
static void source(Buf *o, u32 x) {
  if (x == FP) bputs(o, "(\1U\2)\1R\2");
  else bprintf(o, "\1v%u\2", load_slot(x));
}

static bool plain(u32 x) { return x == FP || (here(x) && G.mark[x]); }

static void linear(Buf *o, const Lin *l, u32 y) {
  Buf parts = {0};
  bool bare = !y && l->n > 0;
  for (u32 k = 0; k < l->n; k++) {
    if (k) bputs(&parts, " + ");
    bool simple = !y && plain(l->t[k].x) && l->t[k].c == 1 && U->blk.p[G.blk].hot;
    simple |= !y && l->n == 1 && !l->k && plain(l->t[k].x) && l->t[k].c == 1 && l->t[k].x != FP;
    bare &= simple;
    if (!simple) put_word(&parts, (Desc){.kind = D_COEF, .x = l->t[k].x, .y = y, .c = l->t[k].c}), bputs(&parts, " * ");
    source(&parts, l->t[k].x);
  }
  if (!bare || l->k) {
    if (l->n) bputs(&parts, " + ");
    put_word(&parts, (Desc){.kind = D_CONST, .y = y, .l = *l, .free = y && !val(y)->multi});
  }
  vpush(*o, '('), bput(o, parts.p, parts.n), vpush(*o, ')'), free(parts.p);
}
static void exact(Buf *o, const Lin *l) { linear(o, l, 0); }

static u32 temp(const Lin *l) {
  Buf b = {0};
  exact(&b, l);
  u32 k = G.temps++;
  bprintf(&G.t, "const \1U\2 \1t%u\2 = ", k), bput(&G.t, b.p, b.n), bputs(&G.t, ";\n"), free(b.p);
  return k;
}
static void vector(Buf *o, const Lin *l) {
  u32 x = l->t[0].x;
  if (here(x) && G.mark[x]) { source(o, x); return; }
  vpush(*o, '('), source(o, x), bputs(o, " + (\1V\2){");
  put_word(o, (Desc){.kind = D_VIN, .x = x}), bputs(o, ", ");
  put_word(o, (Desc){.kind = D_VIN, .x = x, .lane = 1}), bputs(o, "})");
}
static u32 vtemp(const Lin *l) {
  Buf b = {0};
  vector(&b, l);
  u32 k = G.temps++;
  bprintf(&G.t, "const \1V\2 \1t%u\2 = ", k), bput(&G.t, b.p, b.n), bputs(&G.t, ";\n"), free(b.p);
  return k;
}

static bool leaves(u32 x) { return val(x)->multi || val(x)->uses > G.inside[x] - 1; }
static u32 open_out(u32 x) {
  vpush(G.made, x);
  return ++G.locals;
}
static void close_out(u32 x, u32 local) {
  if (!val(x)->multi) G.local[x] = local, vpush(G.touched, x);
  if (!leaves(x)) return;
  bool vec = val(x)->cls == C_VEC;
  vpush(G.wr, x), bputs(&G.end, vec ? "*(\1V\2 *)(\1R\2 + " : "\1R\2[");
  put_field(&G.end, (Desc){.kind = D_SLOT, .x = x});
  bprintf(&G.end, vec ? ") = \1v%u\2;\n" : "] = \1v%u\2;\n", local);
}
static void result(u32 x, const char *s, u32 n) {
  u32 local = open_out(x);
  bprintf(&G.t, "const \1%c\2 \1v%u\2 = ", val(x)->cls == C_VEC ? 'V' : 'U', local);
  bool fresh = !val(x)->multi;
  if (!leaves(x)) G.mark[x] = 1, desc((Desc){.kind = D_RAW, .y = x}), bput(&G.t, s, n);
  else if (val(x)->cls == C_VEC) {
    vpush(G.t, '('), bput(&G.t, s, n), bputs(&G.t, ") + (\1V\2){");
    put_word(&G.t, (Desc){.kind = D_VOUT, .y = x, .free = fresh}), bputs(&G.t, ", ");
    put_word(&G.t, (Desc){.kind = D_VOUT, .y = x, .lane = 1, .free = fresh}), vpush(G.t, '}');
  } else {
    put_word(&G.t, (Desc){.kind = D_FACTOR, .y = x, .c = 1, .free = fresh});
    bputs(&G.t, " * (\1U\2)("), bput(&G.t, s, n), bputs(&G.t, ") + ");
    put_word(&G.t, (Desc){.kind = D_SHIFT, .y = x, .free = fresh});
  }
  bputs(&G.t, ";\n"), close_out(x, local);
}
static void results(u32 x, Buf *b) { result(x, b->p, b->n), free(b->p); }

static const char *slot_name(const Slot *s) { return s->ty == T_VOID && !s->agg ? "void" : M->ct.p[s->ct].name; }

static void unpack(Buf *o, u8 ty, u32 ct, const Lin *l, u32 *used) {
  Class cls;
  Ins i = {.ty = ty, .ct = ct};
  u32 n = shape_of(&i, &cls);
  if (ty == T_I128) {
    u32 a = temp(l), b = temp(l + 1);
    bprintf(o, "((unsigned __int128)\1t%u\2 << 64 | \1t%u\2)", b, a);
  } else if (ty == T_F64 || ty == T_F32) bputs(o, ty == T_F64 ? "\1D\2(" : "\1S\2((unsigned)"), exact(o, l), vpush(*o, ')');
  else if (ty == T_PTR) bputs(o, "(char *)"), exact(o, l);
  else if (ty != T_NAT) {
    static const char *const t[] = {"", "(unsigned char)", "(unsigned short)", "(unsigned)", "(unsigned long)"};
    bputs(o, t[ty]), exact(o, l);
  } else {
    u32 s = M->ct.p[ct].size, k = G.temps++, *part = xalloc(NULL, n * sizeof *part);
    for (u32 p = 0; p < n; p++) part[p] = cls == C_VEC ? vtemp(l + p) : temp(l + p);
    bprintf(&G.t, "%s \1t%u\2;\n", M->ct.p[ct].name, k);
    for (u32 p = 0; p < n; p++) bprintf(&G.t, "__builtin_memcpy((char *)&\1t%u\2 + %u, &\1t%u\2, %u);\n", k, p * 16, part[p],
      cls == C_VEC ? MIN(16, s - p * 16) : s);
    bprintf(o, "\1t%u\2", k), free(part);
  }
  *used += n;
}
static void pack(const Node *n, u8 ty, u32 ct, u32 from) {
  Buf b = {0};
  if (ty == T_I128) {
    bprintf(&b, "(unsigned long)\1t%u\2", from), results(n->out, &b);
    b = (Buf){0}, bprintf(&b, "(unsigned long)(\1t%u\2 >> 64)", from), results(n->out + 1, &b);
  } else if (ty == T_F64 || ty == T_F32) bprintf(&b, "\1%c\2(\1t%u\2)", ty == T_F64 ? 'd' : 's', from), results(n->out, &b);
  else if (ty != T_NAT) bprintf(&b, "(unsigned long)\1t%u\2", from), results(n->out, &b);
  else {
    u32 s = M->ct.p[ct].size, first = G.temps;
    G.temps += n->nout;
    for (u32 p = 0; p < n->nout; p++) {
      bool vec = val(n->out + p)->cls == C_VEC;
      bprintf(&G.t, vec ? "\1V\2 \1t%u\2 = {0};\n" : "\1U\2 \1t%u\2 = 0;\n", first + p);
      bprintf(&G.t, "__builtin_memcpy(&\1t%u\2, (const char *)&\1t%u\2 + %u, %u);\n", first + p, from, p * 16,
              vec ? MIN(16, s - p * 16) : s);
    }
    for (u32 p = 0; p < n->nout; p++) b = (Buf){0}, bprintf(&b, "\1t%u\2", first + p), results(n->out + p, &b);
  }
}

static const char *const utype[] = {"void", "unsigned char", "unsigned short", "unsigned", "unsigned long", "unsigned __int128",
  "float", "double", "char *"};
typedef struct { const Node *n; u32 v[24], k; char *s[24]; } Names;
static const char *operand(void *ctx, u32 v) {
  Names *q = ctx;
  for (u32 k = 0; k < q->k; k++) if (q->v[k] == v) return q->s[k];
  die("internal: unnamed operand");
}
static void raw_text(const Node *n) {
  Fn *f = U->f;
  Ins *i = f->ins.p + n->ins;
  Names q = {.n = n};
  u32 *use[24], c = ir_uses(f, i, use, LEN(use)), at = 0;
  const Lin *l = U->lin.p + n->in;
  for (u32 k = 0; k < c; k++) {
    const Ins *a = f->ins.p + *use[k];
    Class cls;
    u32 np = shape_of(a, &cls), known = 0, skip = 0;
    while (known < q.k && q.v[known] != *use[k]) known++;
    if (known < q.k) { at += np; continue; }
    Buf b = {0};
    unpack(&b, a->ty, a->ct, l + at, &skip), at += np;
    u32 t = G.temps++;
    bprintf(&G.t, "%s \1t%u\2 = %.*s;\n", a->ty == T_NAT ? M->ct.p[a->ct].name : utype[a->ty], t, (int)b.n, b.p), free(b.p);
    q.v[q.k] = *use[k], q.s[q.k++] = xfmt("\1t%u\2", t);
  }
  Buf b = {0};
  Irc c0 = {operand, &q, &R, 0};
  irc_ins(M, f, n->ins, &c0, &b);
  if (i->ty) {
    u32 t = G.temps++;
    bprintf(&G.t, "%s \1t%u\2 = %.*s;\n", i->ty == T_NAT ? M->ct.p[i->ct].name : utype[i->ty], t, (int)b.n, b.p);
    pack(n, i->ty, i->ct, t);
  } else bput(&G.t, b.p, b.n), bputs(&G.t, ";\n");
  for (u32 k = 0; k < q.k; k++) free(q.s[k]);
  free(b.p);
}
static void call_text(const Node *n) {
  const Ins *i = ins(n->ins);
  const Sig *g = M->sig.p + i->sig;
  const Lin *l = U->lin.p + n->in;
  Buf b = {0};
  u32 at = 1, back = n->nin - 1;
  if (g->ret.agg) bprintf(&b, "*(%s *)", slot_name(&g->ret)), exact(&b, l + back), bputs(&b, " = ");
  bprintf(&b, "((%s (*)(", slot_name(&g->ret));
  for (u32 k = 0; k < g->narg; k++) bprintf(&b, "%s%s", k ? ", " : "", slot_name(g->arg + k));
  bputs(&b, g->variadic ? g->narg ? ", ...))" : "))" : g->narg ? "))" : "void))"), exact(&b, l), vpush(b, ')'), vpush(b, '(');
  for (u32 k = 0; k < i->nlist; k++) {
    const Ins *a = ins(U->f->pool.p[i->list + k]);
    if (k) bputs(&b, ", ");
    if (k < g->narg && g->arg[k].agg) bprintf(&b, "*(%s *)", slot_name(g->arg + k)), exact(&b, l + at++);
    else {
      if (k < g->narg && a->ty != T_NAT) bprintf(&b, "(%s)", slot_name(g->arg + k));
      unpack(&b, a->ty, a->ct, l + at, &at);
    }
  }
  vpush(b, ')');
  if (n->nout) {
    u32 t = G.temps++;
    if (i->ty == T_NAT) bprintf(&G.t, "%s \1t%u\2 = %.*s;\n", M->ct.p[i->ct].name, t, (int)b.n, b.p);
    else bprintf(&G.t, "%s \1t%u\2 = (%s)%.*s;\n", utype[i->ty], t, utype[i->ty], (int)b.n, b.p);
    pack(n, i->ty, i->ct, t);
  } else bput(&G.t, b.p, b.n), bputs(&G.t, ";\n");
  free(b.p);
}

static void leave(void) { bputs(&G.end, "\1J\2;\n"); }
static void edge_text(const char *target, u32 count) {
  static const u8 kind[] = {D_LAND, D_FAR, D_EDGE};
  static const char name[] = "lfe";
  bool split = count == 2 && U->blk.p[G.blk].hot;
  u32 live = field((Desc){.kind = D_LIVE});
  bprintf(&G.end, "const \1U\2 \1h\2 = \1o\2 + \1R\2[\1i%u\2];\n", live);
  if (split) {
    u32 far = word((Desc){.kind = D_FAR, .y = 1});
    for (u32 z = 0; z < 2; z++) {
      bprintf(&G.end, z ? "const \1U\2 " : "if (%s) {\nconst \1U\2 ", target);
      bputs(&G.end, "\1l\2 = "), put_word(&G.end, (Desc){.kind = D_LAND, .lane = (u8)z});
      bputs(&G.end, ", \1e\2 = "), put_word(&G.end, (Desc){.kind = D_EDGE, .lane = (u8)z});
      bprintf(&G.end, ", \1f\2 = \1w%u\2%s;\n", far, z ? "" : " >> 32"), leave();
      if (!z) bputs(&G.end, "}\n");
    }
    return;
  }
  bputs(&G.end, "const \1U\2 ");
  for (u32 k = 0; k < 3; k++) {
    bprintf(&G.end, k ? ", \1%c\2 = " : "\1%c\2 = ", name[k]);
    if (count == 1) put_word(&G.end, (Desc){.kind = kind[k]});
    else if (k == 1) put_word(&G.end, (Desc){.kind = D_FAR, .y = 1}), bprintf(&G.end, " >> (%s & 32)", target);
    else {
      u32 a = word((Desc){.kind = kind[k]}), c = word((Desc){.kind = kind[k], .lane = 1});
      bprintf(&G.end, "\1w%u\2 ^ ((\1w%u\2 ^ \1w%u\2) & %s)", c, a, c, target);
    }
  }
  bputs(&G.end, ";\n"), leave();
}

static void node_text(const Node *n) {
  const Lin *l = U->lin.p + n->in;
  Buf b = {0};
  u32 x = n->out, p, q, r;
  switch (n->kind) {
  case N_LIN: {
    linear(&b, l, x), r = open_out(x);
    bprintf(&G.t, "const \1U\2 \1v%u\2 = %.*s;\n", r, (int)b.n, b.p), close_out(x, r), free(b.p);
    break;
  }
  case N_PICK: {
    p = temp(l + 1), linear(&b, l, x), q = load_slot(x), r = open_out(x);
    bprintf(&G.t, "const \1U\2 \1v%u\2 = \1v%u\2 ^ ((\1v%u\2 ^ %.*s) & (0 - \1t%u\2));\n", r, q, q, (int)b.n, b.p, p);
    close_out(x, r), free(b.p);
    break;
  }
  case N_BIT:
    p = temp(l), q = temp(l + 1);
    if (!leaves(x)) G.mark[x] = 1, desc((Desc){.kind = D_RAW, .y = x});
    for (u32 k = 0; k < 3; k++) {
      put_word(&b, (Desc){.kind = D_FACTOR, .y = x, .c = n->c[k]});
      if (!k) bprintf(&b, " * (\1t%u\2 & \1t%u\2) + ", p, q);
      else bprintf(&b, " * \1t%u\2%s", k == 1 ? p : q, k == 1 ? " + " : "");
    }
    if (leaves(x)) bputs(&b, " + "), put_word(&b, (Desc){.kind = D_SHIFT, .y = x, .free = !val(x)->multi});
    r = open_out(x), bprintf(&G.t, "const \1U\2 \1v%u\2 = %.*s;\n", r, (int)b.n, b.p), close_out(x, r), free(b.p);
    break;
  case N_MUL: exact(&b, l), bputs(&b, " * "), exact(&b, l + 1), results(x, &b); break;
  case N_HIGH:
    p = temp(l), q = temp(l + 1);
    bprintf(&b, "(\1U\2)((unsigned __int128)\1t%u\2 * \1t%u\2 >> 64)", p, q), results(x, &b);
    break;
  case N_SHR:
    exact(&b, l), bputs(&b, " >> ("), put_field(&b, (Desc){.kind = D_SMALL, .c = n->w}), bputs(&b, " & 63)"), results(x, &b);
    break;
  case N_LESS: vpush(b, '('), exact(&b, l), bputs(&b, " < "), exact(&b, l + 1), vpush(b, ')'), results(x, &b); break;
  case N_SHLV: case N_SHRV:
    exact(&b, l), bputs(&b, n->kind == N_SHLV ? " << (" : " >> ("), exact(&b, l + 1), bputs(&b, " & 63)"), results(x, &b);
    break;
  case N_UDIV: exact(&b, l), bputs(&b, " / "), exact(&b, l + 1), results(x, &b); break;
  case N_SDIV: bputs(&b, "(long)"), exact(&b, l), bputs(&b, " / (long)"), exact(&b, l + 1), results(x, &b); break;
  case N_LOAD:
    p = temp(l);
    if (n->c[0] == C_VEC && n->w == 16) bprintf(&b, "*(const \1A16\2 *)\1t%u\2", p);
    else if (n->c[0] == C_VEC || n->w & (n->w - 1)) {
      q = G.temps++;
      bprintf(&G.t, "\1%c\2 \1t%u\2 = %s;\n__builtin_memcpy(&\1t%u\2, (const char *)\1t%u\2, %u);\n", n->c[0] == C_VEC ? 'V' : 'U', q,
              n->c[0] == C_VEC ? "{0}" : "0", q, p, n->w);
      bprintf(&b, "\1t%u\2", q);
    } else bprintf(&b, "(\1U\2)*(const %s\1A%u\2 *)\1t%u\2", n->vol ? "volatile " : "", n->w, p);
    results(x, &b);
    break;
  case N_STORE:
    p = temp(l);
    if (n->c[0] == C_VEC) q = vtemp(l + 1);
    else q = temp(l + 1);
    if (n->c[0] == C_VEC && n->w == 16) bprintf(&G.t, "*(\1A16\2 *)\1t%u\2 = \1t%u\2;\n", p, q);
    else if (n->c[0] == C_VEC || n->w & (n->w - 1)) bprintf(&G.t, "__builtin_memcpy((char *)\1t%u\2, &\1t%u\2, %u);\n", p, q, n->w);
    else bprintf(&G.t, "*(%s\1A%u\2 *)\1t%u\2 = (\1A%u\2)\1t%u\2;\n", n->vol ? "volatile " : "", n->w, p, n->w, q);
    break;
  case N_FMA: case N_FDIV: {
    const char *in = n->w == 8 ? "\1D\2(" : "\1S\2((unsigned)";
    bprintf(&b, "\1%c\2(", n->w == 8 ? 'd' : 's');
    if (n->kind == N_FMA) bprintf(&b, "\1M%u\2(", n->w);
    bputs(&b, in), exact(&b, l), bputs(&b, n->kind == N_FMA ? "), " : ") / "), bputs(&b, in), exact(&b, l + 1), vpush(b, ')');
    if (n->kind == N_FMA) bprintf(&b, ", %s", in), exact(&b, l + 2), bputs(&b, "))");
    vpush(b, ')'), results(x, &b);
    break;
  }
  case N_FCMP: {
    const char *in = n->w == 8 ? "\1D\2(" : "\1S\2((unsigned)";
    p = G.temps++, q = G.temps++;
    for (u32 k = 0; k < 2; k++) {
      Buf e = {0};
      exact(&e, l + k);
      bprintf(&G.t, "const %s \1t%u\2 = %s%.*s);\n", n->w == 8 ? "double" : "float", k ? q : p, in, (int)e.n, e.p), free(e.p);
    }
    put_word(&b, (Desc){.kind = D_IMM, .c = n->c[0]}), bprintf(&b, " * (\1U\2)(\1t%u\2 < \1t%u\2) + ", p, q);
    put_word(&b, (Desc){.kind = D_IMM, .c = n->c[1]}), bprintf(&b, " * (\1U\2)(\1t%u\2 == \1t%u\2)", p, q);
    results(x, &b);
    break;
  }
  case N_CVT: {
    static const char *const f[] = {"\1d\2((double)(long)", "\1d\2((double)", "\1s\2((float)(long)", "\1s\2((float)",
      "(\1U\2)(int)(\1D\2(", "(\1U\2)(unsigned)(\1D\2(", "(\1U\2)(int)(\1S\2((unsigned)", "(\1U\2)(unsigned)(\1S\2((unsigned)",
      "(\1U\2)(long)(\1D\2(", "(\1U\2)(unsigned long)(\1D\2(", "(\1U\2)(long)(\1S\2((unsigned)",
      "(\1U\2)(unsigned long)(\1S\2((unsigned)", "\1s\2((float)\1D\2(", "\1d\2((double)\1S\2((unsigned)"};
    bputs(&b, f[n->w]), exact(&b, l), bputs(&b, n->w < 4 ? ")" : "))"), results(x, &b);
    break;
  }
  case N_VMOV: vector(&b, l), results(x, &b); break;
  case N_VPICK:
    p = temp(l), q = vtemp(l + 1), r = vtemp(l + 2);
    bprintf(&b, "\1t%u\2 ^ ((\1t%u\2 ^ \1t%u\2) & (\1V\2){0 - \1t%u\2, 0 - \1t%u\2})", r, r, q, p, p), results(x, &b);
    break;
  case N_SYM: {
    bool in = !leaves(x);
    if (in) G.mark[x] = 1, desc((Desc){.kind = D_RAW, .y = x});
    else put_word(&b, (Desc){.kind = D_FACTOR, .y = x, .c = 1, .free = true}), bputs(&b, " * ");
    bputs(&b, "(\1U\2)\1T\2["), put_field(&b, (Desc){.kind = D_SYMBOL, .x = n->sym}), bputs(&b, "] + ");
    put_word(&b, (Desc){.kind = in ? D_SYMKEY : D_SYMOUT, .y = x, .x = n->sym, .free = !in});
    r = open_out(x), bprintf(&G.t, "const \1U\2 \1v%u\2 = %.*s;\n", r, (int)b.n, b.p), close_out(x, r), free(b.p);
    break;
  }
  case N_RAW: raw_text(n); break;
  case N_COPY: case N_FILL:
    p = temp(l), q = temp(l + 1), r = temp(l + 2);
    bprintf(&G.t, n->kind == N_COPY ? "__builtin_memcpy((char *)\1t%u\2, (const char *)\1t%u\2, \1t%u\2);\n" :
            "__builtin_memset((char *)\1t%u\2, (int)\1t%u\2, \1t%u\2);\n", p, q, r);
    break;
  case N_CALL: call_text(n); break;
  case N_INNER: {
    for (u32 k = 0; k < n->nin; k++) if (l[k].n) vpush(G.rd, l[k].t[0].x);
    for (u32 k = 0; k < n->nout; k++) {
      vpush(G.made, x + k);
      if (val(x + k)->uses) vpush(G.wr, x + k);
    }
    u32 live = field((Desc){.kind = D_LIVE}), count = field((Desc){.kind = D_INNER, .c = 0}), back = field((Desc){.kind = D_INNER, .c = 1});
    bprintf(&G.t, "\1I\2(\1R\2, \1P\2 + \1N\2, \1K\2, \1o\2 + \1R\2[\1i%u\2], \1i%u\2, \1i%u\2", live, count, back);
    for (u32 k = 2; k < 6; k++) bputs(&G.t, ", "), put_word(&G.t, (Desc){.kind = D_INNER, .c = k});
    bprintf(&G.t, ");\n\1P\2 += 24 * (\1i%u\2 + \1i%u\2);\n", count, back);
    break;
  }
  case N_JMP: G.stop = 1, edge_text(NULL, 1); break;
  case N_BR:
    G.stop = 1, p = temp(l), q = G.temps++;
    bprintf(&G.t, "const \1U\2 \1t%u\2 = 0 - \1t%u\2;\n", q, p);
    char *s = xfmt("\1t%u\2", q);
    edge_text(s, 2), free(s);
    break;
  case N_SWITCH: {
    G.stop = 1, p = temp(l);
    u32 live = field((Desc){.kind = D_LIVE}), size = field((Desc){.kind = D_SMALL, .c = 0, .y = 1});
    bprintf(&G.end, "const \1U\2 \1h\2 = \1o\2 + \1R\2[\1i%u\2];\n", live);
    bprintf(&G.end, "const \1C\2 \1c\2 = \1X%u\2(\1P\2 + \1N\2, \1K\2, \1t%u\2, \1i%u\2", U->blk.p[G.blk].hot, p, size);
    static const u8 kind[] = {D_SALT, D_LAND, D_FAR, D_EDGE};
    for (u32 k = 0; k < 4; k++) bputs(&G.end, ", "), put_word(&G.end, (Desc){.kind = kind[k]});
    bputs(&G.end, ");\nconst \1U\2 \1l\2 = \1c\2.a, \1f\2 = \1c\2.b, \1e\2 = \1c\2.c;\n"), leave();
    break;
  }
  case N_RET:
    for (u32 k = 0; k < U->ret.n; k++) vpush(G.rd, U->ret.p[k]);
    G.stop = 1, bputs(&G.end, "\1Z\2;\n"); break;
  case N_STOP: G.stop = 1, bputs(&G.end, "\1Q\2();\n"); break;
  }
}

static void render(u32 blk, Group *g, bool first) {
  G.blk = blk, G.g = g, G.stop = 0, G.words = G.fields = G.locals = G.temps = 0;
  G.t.n = G.end.n = G.d.n = G.rd.n = G.wr.n = G.made.n = G.touched.n = 0;
  const Blk *q = U->blk.p + blk;
  for (u32 k = 0; k < g->n.n; k++) {
    const Node *n = U->node.p + g->n.p[k];
    for (u32 j = 0; j < n->nout; j++) if (!val(n->out + j)->multi) G.inside[n->out + j] = 1;
  }
  for (u32 k = 0; k < g->n.n; k++) {
    const Node *n = U->node.p + g->n.p[k];
    for (u32 j = 0; j < n->nin; j++) for (u32 z = 0; z < U->lin.p[n->in + j].n; z++) {
      u32 x = U->lin.p[n->in + j].t[z].x;
      if (G.inside[x]) G.inside[x]++;
    }
  }
  word((Desc){.kind = D_NEXT});
  if (first && q->hot) {
    bputs(&G.t, "\1H0\2if (__builtin_expect("), put_word(&G.t, (Desc){.kind = D_CHECK});
    bputs(&G.t, " != \1K\2, 0)) \1Q\2();\n");
  }
  for (u32 k = 0; k < g->n.n; k++) node_text(U->node.p + g->n.p[k]);
  bput(&G.t, G.end.p, G.end.n);
  if (!G.stop) bputs(&G.t, "\1G\2;\n");
  for (u32 k = 0; k < g->n.n; k++) {
    const Node *n = U->node.p + g->n.p[k];
    for (u32 j = 0; j < n->nout; j++) G.inside[n->out + j] = 0, G.mark[n->out + j] = 0;
  }
  for (u32 k = 0; k < G.touched.n; k++) G.local[G.touched.p[k]] = 0;
}

typedef struct { u32 need; VecU out; } Dep;
static struct { Vec(Dep) d; u32 *def; } S;

static void after(u32 a, u32 b) {
  if (a == b) return;
  VecU *o = &S.d.p[a].out;
  for (u32 k = 0; k < o->n; k++) if (o->p[k] == b) return;
  vpush(*o, b), S.d.p[b].need++;
}
static bool reads(const Node *n, u32 x) {
  for (u32 j = 0; j < n->nin; j++) for (u32 z = 0; z < U->lin.p[n->in + j].n; z++) if (U->lin.p[n->in + j].t[z].x == x) return true;
  return false;
}

static void build_deps(Blk *q) {
  VecU *l = &q->node;
  for (u32 k = 0; k < S.d.n; k++) free(S.d.p[k].out.p);
  S.d.n = 0;
  for (u32 k = 0; k < l->n; k++) vpush(S.d, ((Dep){0}));
  u32 wall = NONE;
  VecU since = {0}, fresh = {0};
  for (u32 k = 0; k < l->n; k++) {
    const Node *n = U->node.p + l->p[k];
    for (u32 j = 0; j < n->nin; j++) for (u32 z = 0; z < U->lin.p[n->in + j].n; z++) {
      u32 x = U->lin.p[n->in + j].t[z].x;
      if (S.def[x] != NONE) after(S.def[x], k);
    }
    for (u32 j = 0; j < n->nout; j++) if (!val(n->out + j)->multi) S.def[n->out + j] = k;
    if (n->effect && wall != NONE) after(wall, k);
    if (n->effect == E_READ) vpush(since, k);
    if (n->effect == E_ALL) {
      for (u32 j = 0; j < since.n; j++) after(since.p[j], k);
      since.n = 0, wall = k;
    }
    if (k + 1 == l->n) for (u32 j = 0; j < k; j++) after(j, k);
    if (n->nout == 1 && val(n->out)->multi) vpush(fresh, k);
  }
  for (u32 k = 0; k < fresh.n; k++) {
    u32 x = U->node.p[l->p[fresh.p[k]]].out;
    for (u32 j = 0; j + 1 < l->n; j++) if (j != fresh.p[k] && reads(U->node.p + l->p[j], x)) after(j, fresh.p[k]);
  }
  for (u32 k = 0; k < l->n; k++) {
    const Node *n = U->node.p + l->p[k];
    for (u32 j = 0; j < n->nout; j++) S.def[n->out + j] = NONE;
  }
  free(since.p), free(fresh.p);
}

static void fit(void) {
  static u32 cap;
  u32 n = U->val.n + 1;
  if (n <= cap) return;
  cap = n;
  S.def = xalloc(S.def, n * sizeof *S.def), memset(S.def, 0xff, n * sizeof *S.def);
  G.local = xalloc(G.local, n * sizeof *G.local), memset(G.local, 0, n * sizeof *G.local);
  G.inside = xalloc(G.inside, n * sizeof *G.inside), memset(G.inside, 0, n * sizeof *G.inside);
  G.mark = xalloc(G.mark, n), memset(G.mark, 0, n);
}

static bool acyclic(Blk *q) {
  fit();
  build_deps(q);
  u32 n = q->node.n, done = 0;
  VecU need = {0}, ready = {0};
  for (u32 k = 0; k < n; k++) {
    vpush(need, S.d.p[k].need);
    if (!need.p[k]) vpush(ready, k);
  }
  while (done < ready.n) {
    const VecU *o = &S.d.p[ready.p[done++]].out;
    for (u32 j = 0; j < o->n; j++) if (!--need.p[o->p[j]]) vpush(ready, o->p[j]);
  }
  bool ok = done == n;
  if (!ok) for (u32 k = 0; k < n; k++) {
    Node m = U->node.p[q->node.p[k]];
    if (!need.p[k] || m.nout != 1 || !val(m.out)->multi || m.kind == N_RAW) continue;
    bool blocks = false;
    for (u32 j = 0; j < n; j++) blocks |= j != k && need.p[j] && reads(U->node.p + q->node.p[j], m.out);
    if (!blocks) continue;
    u32 x = m.out, t = value(val(x)->cls, false);
    Lin src = one(x);
    vpush(U->node, ((Node){.kind = val(x)->cls == C_VEC ? N_VMOV : N_LIN, .in = lins(&src, 1), .nin = 1, .out = t, .nout = 1}));
    for (u32 j = 0; j < n; j++) if (j != k) {
      const Node *o = U->node.p + q->node.p[j];
      if (o->nout && o->out == x) continue;
      for (u32 i = 0; i < o->nin; i++) for (u32 z = 0; z < U->lin.p[o->in + i].n; z++)
        if (U->lin.p[o->in + i].t[z].x == x) U->lin.p[o->in + i].t[z].x = t;
    }
    vpush(q->node, 0);
    memmove(q->node.p + 1, q->node.p, (q->node.n - 1) * sizeof *q->node.p), q->node.p[0] = U->node.n - 1;
    break;
  }
  free(need.p), free(ready.p);
  return ok;
}

static void drop_unused(void) {
  VecU work = {0};
#define EACH_TERM(n, x, ...) for (u32 j_ = 0; j_ < (n)->nin; j_++) for (u32 z_ = 0; z_ < U->lin.p[(n)->in + j_].n; z_++) { \
    u32 x = U->lin.p[(n)->in + j_].t[z_].x; __VA_ARGS__; }
  u32 *def = xalloc(NULL, U->val.n * sizeof *def);
  u8 *gone = xalloc(NULL, U->node.n + 1);
  memset(gone, 0, U->node.n + 1);
  for (u32 x = 0; x < U->val.n; x++) def[x] = NONE, U->val.p[x].uses = 0;
  for (u32 b = 0; b < U->blk.n; b++) for (u32 k = 0; k < U->blk.p[b].node.n; k++) {
    u32 id = U->blk.p[b].node.p[k];
    const Node *n = U->node.p + id;
    EACH_TERM(n, x, U->val.p[x].uses++);
    for (u32 j = 0; j < n->nout; j++) if (!val(n->out + j)->multi) def[n->out + j] = id;
    vpush(work, id);
  }
  while (work.n) {
    u32 id = work.p[--work.n];
    const Node *n = U->node.p + id;
    bool need = gone[id] || n->effect == E_ALL || !n->nout;
    for (u32 j = 0; j < n->nout; j++) need |= val(n->out + j)->multi || val(n->out + j)->uses;
    if (need) continue;
    gone[id] = 1;
    EACH_TERM(n, x, if (!--U->val.p[x].uses && def[x] != NONE) vpush(work, def[x]));
  }
  for (u32 b = 0; b < U->blk.n; b++) {
    VecU *l = &U->blk.p[b].node;
    u32 n = 0;
    for (u32 k = 0; k < l->n; k++) if (!gone[l->p[k]]) l->p[n++] = l->p[k];
    l->n = n;
  }
  free(work.p), free(def), free(gone);
}

static bool alone(const Node *n) { return n->kind == N_INNER || n->kind == N_COPY || n->kind == N_FILL; }

static u32 shape_find(u32 phase, bool add) {
  u32 *slot = shape_slot(&G.t, phase);
  if (!*slot && add) {
    Shape s = {.phase = phase, .words = G.words, .fields = G.fields, .last = G.stop, .entry = G.t.n > 3 && G.t.p[0] == 1 && G.t.p[1] == 'H'};
    bput(&s.text, G.t.p, G.t.n);
    s.bare = xalloc(NULL, G.words + 1), memset(s.bare, 0, G.words + 1);
    for (u32 k = 0; k < G.d.n; k++) if (G.d.p[k].free) s.bare[G.d.p[k].at] = word_mode(G.d.p + k);
    for (u32 k = 0; k < G.words; k++) s.stored += !s.bare[k];
    s.stored += (G.fields + 2) / 4;
    s.bytes = 40 + 10 * G.words + 4 * G.fields + 6 * G.temps + 8 * G.locals;
    vpush(G.shape, s), *slot = G.shape.n;
  }
  return *slot ? *slot - 1 : NONE;
}

static void close_group(u32 b, Group g, bool first) {
  Blk *q = U->blk.p + b;
  render(b, &g, first);
  g.shape = shape_find(0, true);
  for (u32 k = 0; k < G.rd.n; k++) if (G.rd.p[k] != FP) vpush(g.rd, G.rd.p[k]);
  for (u32 k = 0; k < G.wr.n; k++) vpush(g.wr, G.wr.p[k]);
  Shape *s = G.shape.p + g.shape;
  s->count++, s->heat += q->freq, vpush(q->group, g);
}

static void schedule(u32 b) {
  Blk *q = U->blk.p + b;
  build_deps(q);
  for (u32 k = 0; k < q->group.n; k++) free(q->group.p[k].n.p), free(q->group.p[k].rd.p), free(q->group.p[k].wr.p);
  q->group.n = 0;
  u32 n = q->node.n, left = n, top = q->hot ? 40 : 4, start = 0;
  u32 *need = xalloc(NULL, n * sizeof *need);
  u8 *state = xalloc(NULL, n);
  for (u32 k = 0; k < n; k++) need[k] = S.d.p[k].need, state[k] = 0;
#define TAKE(k) do { u32 k_ = (k); state[k_] = 1, left--, vpush(g.n, q->node.p[k_]); \
    for (u32 j_ = 0; j_ < S.d.p[k_].out.n; j_++) need[S.d.p[k_].out.p[j_]]--; } while (0)
  while (left) {
    Group g = {0};
    while (state[start]) start++;
    u32 seed = start;
    while (state[seed] || need[seed]) seed++;
    VecU at = {0};
    vpush(at, seed);
    TAKE(seed);
    bool solo = alone(U->node.p + g.n.p[0]);
    while (!solo && g.n.n < top) {
      u32 best = NONE, points = 0;
      for (u32 k = start; k < n; k++) if (!state[k] && !need[k]) {
        if (alone(U->node.p + q->node.p[k])) continue;
        u32 p = q->hot ? 1 : 0;
        for (u32 j = 0; j < at.n; j++) {
          const VecU *o = &S.d.p[at.p[j]].out;
          for (u32 z = 0; z < o->n; z++) if (o->p[z] == k && k + 1 < n) p += 4;
        }
        if (k + 1 == n) p = q->hot || g.n.n < 3 ? 2 : 0;
        if (p > points) points = p, best = k;
      }
      if (best == NONE) break;
      vpush(g.n, q->node.p[best]);
      render(b, &g, !q->group.n);
      u32 limit = q->hot ? 60 : 20, known = shape_find(0, false);
      g.n.n--;
      if (G.words + G.fields / 4 > limit || (known != NONE && G.shape.p[known].banned)) break;
      vpush(at, best);
      TAKE(best);
    }
    free(at.p), close_group(b, g, !q->group.n);
  }
  free(need), free(state);
}

static void entry_shape(u32 flavour) {
  G.words = G.fields = G.locals = G.temps = G.stop = 0, G.t.n = G.d.n = 0;
  word((Desc){.kind = D_NEXT});
  u32 n = field((Desc){.kind = D_SMALL, .y = 2});
  bprintf(&G.t, "\1H%u\2if (__builtin_expect(\1m\2(\1P\2 + \1N\2, \1K\2, \1i%u\2) != ", flavour, n);
  put_word(&G.t, (Desc){.kind = D_CHECK}), bputs(&G.t, ", 0)) \1Q\2();\n\1G\2;\n");
}

static const u32 *targets(const Node *n, u32 *count) {
  static VecU t;
  t.n = 0;
  if (n->kind == N_JMP || n->kind == N_BR) vpush(t, n->t[0]);
  if (n->kind == N_BR) vpush(t, n->t[1]);
  if (n->kind == N_SWITCH) {
    const Ins *i = ins(n->ins);
    vpush(t, i->t[0]);
    for (u32 k = 1; k < i->nlist; k += 2) vpush(t, U->f->pool.p[i->list + k]);
  }
  *count = t.n;
  return t.p;
}

static void allocate(Unit *u) {
  U = u;
  u32 nv = u->val.n, n = 0, nb = u->blk.n, *id = xalloc(NULL, nv * sizeof *id);
  VecU of = {0};
  for (u32 x = 0; x < nv; x++) id[x] = NONE;
#define NAME(x) (id[x] == NONE ? (void)(id[x] = n++, vpush(of, x)) : (void)0)
  for (u32 b = 0; b < nb; b++) for (u32 k = 0; k < u->blk.p[b].group.n; k++) {
    const Group *g = u->blk.p[b].group.p + k;
    for (u32 j = 0; j < g->rd.n; j++) NAME(g->rd.p[j]);
    for (u32 j = 0; j < g->wr.n; j++) NAME(g->wr.p[j]);
  }
  u32 w = n / 64 + 1;
  u64 *in = xalloc(NULL, (size_t)nb * w * 8), *live = xalloc(NULL, w * 8), *clash = xalloc(NULL, (size_t)(n + 1) * w * 8);
  memset(in, 0, (size_t)nb * w * 8), memset(clash, 0, (size_t)(n + 1) * w * 8);
#define SET(s, i) ((s)[(i) / 64] |= 1ull << (i) % 64)
#define CUT(s, i) ((s)[(i) / 64] &= ~(1ull << (i) % 64))
  for (bool more = true, last = false; more || !last;) {
    last = !more, more = false;
    for (u32 b = nb; b-- > 0;) {
      const Blk *q = u->blk.p + b;
      if (q->gone) continue;
      u32 c;
      const u32 *t = targets(u->node.p + vend(q->node), &c);
      memset(live, 0, w * 8);
      for (u32 k = 0; k < c; k++) for (u32 j = 0; j < w; j++) live[j] |= in[(size_t)t[k] * w + j];
      for (u32 k = q->group.n; k-- > 0;) {
        const Group *g = q->group.p + k;
        if (last) for (u32 j = 0; j < g->wr.n; j++) {
          u64 *row = clash + (size_t)id[g->wr.p[j]] * w;
          for (u32 z = 0; z < w; z++) row[z] |= live[z];
          for (u32 z = 0; z < g->wr.n; z++) SET(row, id[g->wr.p[z]]);
        }
        for (u32 j = 0; j < g->wr.n; j++) CUT(live, id[g->wr.p[j]]);
        for (u32 j = 0; j < g->rd.n; j++) SET(live, id[g->rd.p[j]]);
      }
      for (u32 j = 0; j < w; j++) more |= live[j] != in[(size_t)b * w + j], in[(size_t)b * w + j] = live[j];
    }
  }
  for (u32 k = 0; k < u->param.n; k++) if (id[u->param.p[k]] != NONE) {
    u64 *row = clash + (size_t)id[u->param.p[k]] * w;
    for (u32 j = 0; j < w; j++) row[j] |= in[j];
    for (u32 j = 0; j < u->param.n; j++) if (id[u->param.p[j]] != NONE) SET(row, id[u->param.p[j]]);
  }
  for (u32 a = 0; a < n; a++) for (u32 b = 0; b < n; b++) if (clash[(size_t)a * w + b / 64] >> b % 64 & 1) SET(clash + (size_t)b * w, a);
  u32 top[2] = {0, 0};
  bool *used = xalloc(NULL, n + 1);
  for (u32 c = 0; c < 2; c++) for (u32 k = 0; k < n; k++) {
    if (u->val.p[of.p[k]].cls != c) continue;
    memset(used, 0, n + 1);
    for (u32 j = 0; j < n; j++) if (j != k && clash[(size_t)k * w + j / 64] >> j % 64 & 1 && u->val.p[of.p[j]].cls == c)
      if (u->val.p[of.p[j]].slot != NONE) used[u->val.p[of.p[j]].slot] = true;
    u32 free_ = 0, pick;
    for (u32 j = 0; j < top[c]; j++) free_ += !used[j];
    if (!free_) pick = top[c]++;
    else {
      free_ = rng_below(&R, free_), pick = 0;
      while (used[pick] || free_--) pick++;
    }
    u->val.p[of.p[k]].slot = pick;
  }
  for (u32 k = 0; k < n; k++) {
    Val *v = u->val.p + of.p[k];
    v->slot = v->cls == C_VEC ? v->slot * 2 : v->slot + top[C_VEC] * 2;
  }
  u->regs = MAX(top[C_VEC] * 2 + top[C_INT], 1);
  if (u->regs > 65535) die("%s: too many values", u->f->name);
  u->frame = ((u->regs + 1) & ~1u) + u->mem / 8;
  free(id), free(of.p), free(in), free(live), free(clash), free(used);
}

typedef struct { u32 shape, sym, slot; u64 key; } Entry;
static struct {
  Vec(Entry) table;
  VecU of_sym;
  Vec(u64) code;
  Vec(u64) door;
  u64 m[FLAVOURS], c1, c2, c3, c4, tag;
  u32 s1, arg[5];
  Vec(const char *) name[128];
  const char *go;
  u32 enter[FLAVOURS];
  Vec(Unit) unit;
  VecU order;
} V;

static const char *id(char kind, u32 n) {
  while (V.name[(u32)kind].n <= n) vpush(V.name[(u32)kind], hard_ident(M));
  return V.name[(u32)kind].p[n];
}

static u64 ror(u64 x, u32 n) { return x >> n | x << (64 - n); }
static u64 stream(const Shape *s, u64 key, u32 k) {
  u64 z = key * V.c1, y = (key ^ key >> V.s1) * V.c2;
  return ror(z, s->rot[2 * k]) ^ ror(y, s->rot[2 * k + 1]);
}
static u64 spread(u64 key, u64 n) {
  u64 x = (key ^ n * V.c3) * V.c4;
  return x ^ x >> 31;
}
static void sip(u64 v[4]) {
#define ROL(x, n) ((x) << (n) | (x) >> (64 - (n)))
  v[0] += v[1], v[1] = ROL(v[1], 13) ^ v[0], v[0] = ROL(v[0], 32), v[2] += v[3], v[3] = ROL(v[3], 16) ^ v[2];
  v[0] += v[3], v[3] = ROL(v[3], 21) ^ v[0], v[2] += v[1], v[1] = ROL(v[1], 17) ^ v[2], v[2] = ROL(v[2], 32);
}
static void one_way(u64 x, u64 salt, u64 out[3]) {
  u64 v[4] = {salt ^ V.c1, salt * V.c2, V.c3 ^ salt, V.c4};
  v[3] ^= x, sip(v), sip(v), v[0] ^= x, v[2] ^= 255;
  for (u32 k = 0; k < 3; k++) {
    for (u32 j = 0; j < (k ? 2 : 4); j++) sip(v);
    out[k] = v[0] ^ v[1] ^ v[2] ^ v[3];
  }
}
static void quick(u64 x, u64 salt, u64 out[3]) {
  x = (x ^ salt) * V.c3, x ^= x >> 32, x *= V.c4;
  out[0] = x ^ x >> 29, out[1] = x * V.c1, out[2] = ror(x, 23) * V.c2;
}
static u64 mac(const u64 *w, u32 n, u64 key) {
  u64 h = key, c = V.tag;
  for (u32 k = 0; k < n; k++) h += (w[k] ^ key) * c, c += V.c2 << 1;
  return h ^ h >> 29;
}

static void dress(Shape *s) {
  u32 total = s->words + (s->fields + 2) / 4, n = 0;
  s->rot = xalloc(NULL, 2 * total + 2), s->pos = xalloc(NULL, (total + 1) * sizeof *s->pos);
  VecU at = {0};
  for (u32 k = 0; k < s->stored; k++) vpush(at, k);
  for (u32 k = 0; k < total; k++) {
    s->rot[2 * k] = (u8)(1 + rng_below(&R, 63)), s->rot[2 * k + 1] = (u8)(1 + rng_below(&R, 63)), s->pos[k] = NONE;
    for (u32 j = 0; j < k; j++) if (s->rot[2 * j] == s->rot[2 * k] && s->rot[2 * j + 1] == s->rot[2 * k + 1]) { k--; break; }
  }
  for (u32 k = 0; k < total; k++) if (k >= s->words || !s->bare[k]) {
    u32 j = n + rng_below(&R, s->stored - n), t = at.p[j];
    at.p[j] = at.p[n], s->pos[k] = t, n++;
  }
  s->step = rng(&R), s->name = hard_ident(M), s->seed = rng(&R), free(at.p);
}

static u64 land(u32 shape, u32 flavour) {
  const Entry *e = V.table.p + G.shape.p[shape].id;
  return e->slot | e->key << 16 | (u64)flavour << 47 | rng(&R) << 49;
}
static u32 first_shape(const Blk *q) { return q->hot ? q->group.p[0].shape : V.enter[q->flavour]; }
static u64 door(const Blk *q) { return land(first_shape(q), q->flavour); }

static u32 log_size(const Ins *i) {
  u32 n = 1;
  while (1u << n < i->nlist / 2 * 3 / 2 + 1) n++;
  return n;
}

static u32 extra(const Node *n) {
  if (n->kind == N_SWITCH) return 4u << log_size(ins(n->ins));
  if (n->kind != N_INNER) return 0;
  const Unit *c = V.unit.p + n->sym;
  u32 k = 0, at = 0;
  for (u32 p = 0; p < c->param.n; p++) {
    const Val *v = c->val.p + c->param.p[p];
    if (v->slot != NONE) at += v->cls == C_VEC ? 2 : 1;
  }
  for (u32 p = 0; p < n->nout; p++) if (val(n->out + p)->slot != NONE) k += val(n->out + p)->cls == C_VEC ? 2 : 1;
  return 3 * (at + k);
}

static void give(u32 x) {
  Val *v = val(x);
  if (v->known) return;
  v->known = true;
  if (v->cls == C_INT) v->a = rng(&R) | 1;
}

static void fill(Unit *u, Blk *q, u32 gi, u64 key) {
  U = u;
  Group *g = q->group.p + gi;
  const Shape *s = G.shape.p + g->shape;
  const Node *last = u->node.p + vend(g->n);
  u32 base = V.code.n, blk = (u32)(q - u->blk.p), total = s->words + (s->fields + 2) / 4;
  render(blk, g, !gi);
  u64 *plain_ = xalloc(NULL, (total + 1) * sizeof *plain_);
  for (u32 k = 0; k < total; k++) plain_[k] = rng(&R);
#define PUT(v) (plain_[d->at] = (v))
#define KEYSTREAM stream(s, key, d->at)
  for (u32 k = 0; k < G.d.n; k++) {
    const Desc *d = G.d.p + k;
    u64 f = 0;
    if (d->idx) {
      switch (d->kind) {
      case D_SLOT: f = val(d->x)->slot; break;
      case D_SYMBOL: f = V.table.p[V.of_sym.p[d->x]].slot; break;
      case D_LIVE: {
        u32 c = g->rd.n + g->wr.n, j = c ? rng_below(&R, c) : 0;
        f = c ? val(j < g->rd.n ? g->rd.p[j] : g->wr.p[j - g->rd.n])->slot : rng_below(&R, u->regs);
        break;
      }
      case D_INNER: {
        const Unit *c = V.unit.p + last->sym;
        if (!d->c) for (u32 p = 0; p < c->param.n; p++) {
          const Val *v = c->val.p + c->param.p[p];
          if (v->slot != NONE) f += v->cls == C_VEC ? 2 : 1;
        } else for (u32 p = 0; p < last->nout; p++) if (val(last->out + p)->slot != NONE) f += val(last->out + p)->cls == C_VEC ? 2 : 1;
        break;
      }
      default: f = d->y == 1 ? log_size(ins(last->ins)) : d->c | (rng(&R) & 1023) << 6; break;
      }
      if (!d->at) plain_[0] = (plain_[0] & ~(65535ull << 47)) | f << 47;
      else {
        u32 sh = (d->at - 1) % 4 * 16;
        u64 *w = plain_ + s->words + (d->at - 1) / 4;
        *w = (*w & ~(65535ull << sh)) | f << sh;
      }
      continue;
    }
    Val *x = d->x ? val(d->x) : NULL, *y = d->y && d->y < u->val.n ? val(d->y) : NULL;
    switch (d->kind) {
    case D_RAW: y->known = true, y->a = 1, y->b = y->b2 = 0; break;
    case D_COEF:
      if (d->y) give(d->y);
      PUT(d->c * inverse(x->a) * (d->y ? y->a : 1)); break;
    case D_CONST: {
      if (d->y) give(d->y);
      u64 c = d->l.k, a = d->y ? y->a : 1;
      for (u32 j = 0; j < d->l.n; j++) c -= d->l.t[j].c * inverse(val(d->l.t[j].x)->a) * val(d->l.t[j].x)->b;
      if (d->free) y->b = KEYSTREAM - a * c;
      PUT(a * c + (d->y ? y->b : 0));
      break;
    }
    case D_FACTOR:
      if (d->free) y->known = true, y->a = KEYSTREAM | 1;
      else give(d->y);
      PUT(y->a * d->c); break;
    case D_SHIFT:
      if (d->free) y->b = KEYSTREAM;
      PUT(y->b); break;
    case D_IMM: PUT(d->c); break;
    case D_VIN: PUT(0 - (d->lane ? x->b2 : x->b)); break;
    case D_VOUT: {
      u64 *b = d->lane ? &y->b2 : &y->b;
      if (d->free) *b = KEYSTREAM, y->known = true;
      PUT(*b); break;
    }
    case D_SYMKEY: PUT(0 - V.table.p[V.of_sym.p[d->x]].key); break;
    case D_SYMOUT: y->b = KEYSTREAM + y->a * V.table.p[V.of_sym.p[d->x]].key, PUT(KEYSTREAM); break;
    case D_NEXT:
      if (gi + 1 < q->group.n) plain_[0] = (plain_[0] & 65535ull << 47) | (land(q->group.p[gi + 1].shape, 0) & ~(~0ull << 47));
      break;
    case D_CHECK: PUT(key); break;
    case D_LAND: case D_EDGE: case D_FAR: {
      const Ins *i = last->kind == N_SWITCH ? ins(last->ins) : NULL;
      const Blk *t0 = u->blk.p + (i ? i->t[0] : last->t[d->lane]);
      if (d->kind == D_LAND) PUT(door(t0));
      else if (d->kind == D_EDGE) PUT(t0->key - key);
      else {
        u32 lo = (t0->at - base) * 8;
        if (d->y) PUT((u64)lo << 32 | (u32)((u->blk.p[last->t[1]].at - base) * 8));
        else PUT(rng(&R) << 32 | lo);
      }
      break;
    }
    case D_SALT: PUT(rng(&R)); break;
    case D_INNER: {
      const Unit *c = V.unit.p + last->sym;
      const Blk *t = c->blk.p;
      if (d->c == 2) PUT(t->key - key);
      if (d->c == 3) PUT(door(t));
      if (d->c == 4) PUT((u64)(i64)((i32)(t->at - (base + s->stored)) * 8));
      if (d->c == 5) PUT((u64)c->frame << 32 | c->mem / 8);
      break;
    }
    default: die("internal: unknown word %u", d->kind);
    }
  }
  for (u32 k = 0; k < s->stored; k++) vpush(V.code, 0);
  for (u32 k = 0; k < total; k++) if (s->pos[k] != NONE) V.code.p[base + s->pos[k]] = plain_[k] ^ stream(s, key, k);
  u32 more = 0;
#define MORE(v) do { u64 v_ = (v); vpush(V.code, v_ ^ spread(key, more)), more++; } while (0)
  if (last->kind == N_SWITCH) {
    const Ins *i = ins(last->ins);
    u32 size = 1u << log_size(i);
    u64 salt = 0, *t = xalloc(NULL, size * 4 * sizeof *t);
    for (u32 k = 0; k < G.d.n; k++) if (G.d.p[k].kind == D_SALT) salt = plain_[G.d.p[k].at];
    for (u32 k = 0; k < size * 4; k++) t[k] = rng(&R);
    for (u32 k = 0; k < size; k++) t[4 * k + 3] &= ~(1ull << 32);
    for (u32 k = 0; k < i->nlist; k += 2) {
      u64 h[3], x = u->f->cases.p[u->f->pool.p[i->list + k]] & mask_of(bits_of(ins(i->a)->ty));
      const Blk *to = u->blk.p + u->f->pool.p[i->list + k + 1];
      if (q->hot) quick(x, salt, h);
      else one_way(x, salt, h);
      u32 j = (u32)h[0] & (size - 1);
      while (t[4 * j + 3] >> 32 & 1) j = (j + 1) & (size - 1);
      t[4 * j] = h[0], t[4 * j + 1] = (to->key - key) ^ h[1], t[4 * j + 2] = door(to) ^ h[2];
      t[4 * j + 3] = (rng(&R) | 1) << 32 | (u32)((to->at - base) * 8);
    }
    for (u32 k = 0; k < size * 4; k++) MORE(t[k]);
    free(t);
  }
  if (last->kind == N_INNER) {
    const Unit *c = V.unit.p + last->sym;
    for (u32 p = 0; p < c->param.n; p++) {
      const Val *to = c->val.p + c->param.p[p];
      const Lin *l = u->lin.p + last->in + p;
      if (to->slot == NONE) continue;
      for (u32 z = 0; z < (to->cls == C_VEC ? 2u : 1u); z++) {
        const Val *from = l->n ? val(l->t[0].x) : NULL;
        u64 a = from ? l->t[0].c * inverse(from->a) : 0, k = from ? l->k - a * (z ? from->b2 : from->b) : l->k;
        u32 slot = from ? from->slot + z : rng_below(&R, u->regs);
        MORE(slot | (u64)(to->slot + z) << 16 | rng(&R) << 32);
        MORE(to->a * a);
        MORE(to->a * k + (z ? to->b2 : to->b));
      }
    }
    for (u32 p = 0; p < last->nout; p++) {
      const Val *from = c->val.p + c->ret.p[p];
      Val *to = val(last->out + p);
      if (to->slot == NONE) continue;
      give(last->out + p);
      if (!to->multi) to->b = rng(&R), to->b2 = rng(&R);
      for (u32 z = 0; z < (to->cls == C_VEC ? 2u : 1u); z++) {
        u64 a = to->a * inverse(from->a);
        MORE((from->slot + z) | (u64)(to->slot + z) << 16 | rng(&R) << 32);
        MORE(a);
        MORE((z ? to->b2 : to->b) - a * (z ? from->b2 : from->b));
      }
    }
  }
  if (more != g->extra || V.code.n != q->at + g->at + s->stored + more) die("internal: instruction size");
  free(plain_);
}

static const char *local(char k, const char *num) { return id(k, (u32)strtoul(num, NULL, 10)); }

static void share(const Shape *s, const char *d, Buf *o) {
  u64 odd = s->seed | 1;
  u32 n = 7 + (u32)(s->seed >> 58) % 40;
  switch (s->seed >> 40 & 3) {
  case 0: bprintf(o, "%s * %#llxul", d, (unsigned long long)odd); break;
  case 1: bprintf(o, "(%s ^ %s >> %u) + %#llxul", d, d, n, (unsigned long long)odd); break;
  case 2: bprintf(o, "((%s >> %u | %s << %u) ^ %#llxul)", d, n, d, 64 - n, (unsigned long long)odd); break;
  default: bprintf(o, "(%#llxul - %s * %#llxul)", (unsigned long long)odd, d, (unsigned long long)(s->seed >> 7 | 1)); break;
  }
}

static void expand(const Shape *s, Buf *o) {
  const char *k = id('K', 0), *p = id('P', 0), *q = id('O', 0), *r = id('R', 0), *d = id('o', 0);
  for (u32 at = 0; at < s->text.n; at++) {
    const char *t = s->text.p + at;
    if (*t != 1) { vpush(*o, *t); continue; }
    char num[16] = {0};
    u32 n = 0;
    while (t[2 + n] != 2) num[n] = t[2 + n], n++;
    at += 2 + n;
    u32 v = (u32)strtoul(num, NULL, 10);
    switch (t[1]) {
    case 'i':
      if (!v) bprintf(o, "(%s >> 47 & 65535)", id('w', 0));
      else bprintf(o, (v - 1) % 4 ? "(%s >> %u & 65535)" : "(%s & 65535)", id('w', s->words + (v - 1) / 4), (v - 1) % 4 * 16);
      break;
    case 'H': break;
    case 'N': bprintf(o, "%u", s->stored * 8); break;
    case 'G':
      bprintf(o, "%s(%s[%s & 65535] - (%s >> 16 & 0x7fffffff), %s, %s + %u, %s, %s + %#llxul, %s)", id('j', 0), id('T', 0), id('w', 0),
              id('w', 0), r, p, s->stored * 8, q, k, (unsigned long long)s->step, d);
      break;
    case 'J': {
      const char *h = id('h', 0), *l = id('l', 0), *g = id('g', 0);
      bprintf(o, "const %s %s = ", id('U', 0), g), share(s, h, o);
      bprintf(o, ";\n%s(%s[%s & 65535] - (%s >> 16 & 0x7fffffff), %s, %s + (%s)(int)%s - %s, %s, %s + %s + %s * %s[%s >> 47 & 3], %s)",
              id('j', 0), id('T', 0), l, l, r, p, id('U', 0), id('f', 0), g, g, k, id('e', 0), h, id('q', 0), l, h);
      break;
    }
    default: bputs(o, t[1] == 'w' || t[1] == 'v' || t[1] == 't' || t[1] == 'A' || t[1] == 'M' || t[1] == 'X' ? local(t[1], num) : id(t[1], 0));
    }
  }
}

static void handler(const Shape *s, Buf *o) {
  const char *k = id('K', 0), *p = id('P', 0), *q = id('O', 0), *z = id('z', 0), *y = id('y', 0), *u = id('U', 0);
  bprintf(o, "static %s %s %s(%s) {\n%s\n", guard_code(M), id('a', 0), s->name, id('a', 1), id('b', 0));
  if (s->entry) {
    bprintf(o, "%s -= %s * %#llxul, %s += %s;\n", k, id('o', 0), (unsigned long long)V.m[s->text.p[2] - '0'], p, q);
  }
  bprintf(o, "const %s %s = %s * %#llxul, %s = (%s ^ %s >> %u) * %#llxul;\n", u, z, k, (unsigned long long)V.c1, y, k, k, V.s1,
          (unsigned long long)V.c2);
  u32 total = s->words + (s->fields + 2) / 4;
  for (u32 j = 0; j < total; j++) {
    u32 a = s->rot[2 * j], b = s->rot[2 * j + 1];
    bprintf(o, "const %s %s = ", u, id('w', j));
    if (s->pos[j] != NONE) bprintf(o, "*(const %s *)(%s + %u) ^ ", id('A', 8), p, s->pos[j] * 8);
    else vpush(*o, '(');
    bprintf(o, "(%s >> %u | %s << %u) ^ (%s >> %u | %s << %u)", z, a, z, 64 - a, y, b, y, 64 - b);
    bputs(o, s->pos[j] != NONE ? ";\n" : ")");
    if (s->pos[j] == NONE) bputs(o, s->bare[j] == 2 ? " | 1;\n" : ";\n");
  }
  expand(s, o), bputs(o, "}\n");
}

static void helpers(Buf *o) {
  const char *u = id('U', 0), *v = id('V', 0), *r = id('R', 0), *p = id('P', 0), *s = id('O', 0), *k = id('K', 0), *d = id('o', 0);
  const char *x = id('x', 0), *n = id('n', 0), *h = id('h', 0), *c = id('c', 0), *t = id('T', 0), *l = id('l', 0), *f = id('f', 0);
  const char *e = id('e', 0), *i = id('i', 0), *j = id('u', 0), *st = id('Y', 0), *fn = id('F', 0), *g = id('g', 0), *a8 = id('A', 8);
  const char *in = "static inline __attribute__((always_inline, unused))", *names[5] = {r, p, s, k, d};
#define N(x) ((unsigned long long)(x))
  bprintf(o, "typedef unsigned long %s;\ntypedef unsigned long %s __attribute__((vector_size(16), may_alias));\n", u, v);
  static const char *const t0[] = {"unsigned char", "unsigned short", "unsigned", "unsigned long"};
  for (u32 q = 0; q < 4; q++) bprintf(o, "typedef %s %s __attribute__((aligned(1), may_alias));\n", t0[q], id('A', 1u << q));
  bprintf(o, "typedef %s %s __attribute__((aligned(1), may_alias));\ntypedef struct { %s a, b, c; } %s;\n", v, id('A', 16), u, id('C', 0));
  bprintf(o, "%s double %s(%s %s) { union { %s a; double b; } %s = {%s}; return %s.b; }\n", in, id('D', 0), u, x, u, c, x, c);
  bprintf(o, "%s %s %s(double %s) { union { double a; %s b; } %s = {%s}; return %s.b; }\n", in, u, id('d', 0), x, u, c, x, c);
  bprintf(o, "%s float %s(unsigned %s) { union { unsigned a; float b; } %s = {%s}; return %s.b; }\n", in, id('S', 0), x, c, x, c);
  bprintf(o, "%s %s %s(float %s) { union { float a; unsigned b; } %s = {%s}; return %s.b; }\n", in, u, id('s', 0), x, c, x, c);
  for (u32 q = 0; q < 2; q++) {
    const char *ty = q ? "float" : "double";
    bprintf(o, "%s %s %s(%s %s, %s %s, %s %s) {\n#ifdef __aarch64__\n  return __builtin_fma%s(%s, %s, %s);\n#else\n  return %s * %s + %s;\n#endif\n}\n",
            in, ty, id('M', q ? 4 : 8), ty, x, ty, n, ty, c, q ? "f" : "", x, n, c, x, n, c);
  }
  bputs(o, "#if defined __has_attribute\n#if __has_attribute(preserve_none)\n");
  bprintf(o, "#define %s __attribute__((preserve_none))\n#endif\n#endif\n#ifndef %s\n#define %s\n#endif\n", id('B', 0), id('B', 0), id('B', 0));
  bprintf(o, "#if defined __has_attribute\n#if __has_attribute(musttail)\n#define %s\n#endif\n#endif\n", id('B', 1));
  bprintf(o, "#ifdef %s\n#define %s %s void\n#define %s ", id('B', 1), id('a', 0), id('B', 0), id('a', 1));
  for (u32 q = 0; q < 5; q++) bprintf(o, "%s%s %s%s", q ? ", " : "", u, V.arg[q] ? "" : "*", names[V.arg[q]]);
  bprintf(o, "\n#define %s (void)%s, (void)%s, (void)%s, (void)%s, (void)%s;\ntypedef %s %s(%s);\n", id('b', 0), r, p, s, k, d, id('a', 0), fn, id('a', 1));
  static const char *const m[] = {"a", "b", "c", "d", "e"};
  bprintf(o, "#define %s(z, a, b, c, d, e) __attribute__((musttail)) return ((%s *)(z))(", id('j', 0), fn);
  for (u32 q = 0; q < 5; q++) bprintf(o, "%s%s", q ? ", " : "", m[V.arg[q]]);
  bprintf(o, ")\n#define %s return\n#define %s(z, a, b, c, d, e) ((%s *)(z))(", id('Z', 0), id('j', 1), fn);
  for (u32 q = 0; q < 5; q++) bprintf(o, "%s%s", q ? ", " : "", m[V.arg[q]]);
  bprintf(o, ")\n#else\ntypedef struct { %s *a, b, c, d, e; const char *z; } %s;\n#define %s void\n#define %s %s *%s\ntypedef void %s(%s *);\n",
          u, st, id('a', 0), id('a', 1), st, i, fn, st);
  bprintf(o, "#define %s %s *%s = %s->a, %s = %s->b, %s = %s->c, %s = %s->d, %s = %s->e; (void)%s, (void)%s, (void)%s, (void)%s, (void)%s;\n",
          id('b', 0), u, r, i, p, i, s, i, k, i, d, i, r, p, s, k, d);
  bprintf(o, "#define %s(q, f, g, h, i, j) do { %s->z = (q), %s->a = (f), %s->b = (g), %s->c = (h), %s->d = (i), %s->e = (j); return; } while (0)\n",
          id('j', 0), i, i, i, i, i, i);
  bprintf(o, "#define %s do { %s->z = 0; return; } while (0)\n", id('Z', 0), i);
  bprintf(o, "#define %s(q, f, g, h, i, j) do { %s %s = {(f), (g), (h), (i), (j), (q)}; while (%s.z) ((%s *)%s.z)(&%s); } while (0)\n#endif\n",
          id('j', 1), st, c, c, fn, c, c);
  bprintf(o, "%s %s %s(%s %s, %s %s) { %s = (%s ^ %s * %#llxul) * %#llxul; return %s ^ %s >> 31; }\n", in, u, id('k', 0), u, k, u, n, k, k, n,
          N(V.c3), N(V.c4), k, k);
  bprintf(o, "static __attribute__((noinline, unused)) %s %s %s(%s %s, %s %s, %s %s) {\n  %s %s = %s, %s = %#llxul;\n"
          "  for (%s %s = 0; %s < %s; %s++) %s += (((const %s *)%s)[%s] ^ %s) * %s, %s += %#llxul;\n  return %s ^ %s >> 29;\n}\n",
          guard_code(M), u, id('m', 0), u, p, u, k, u, n, u, h, k, c, N(V.tag), u, i, i, n, i, h, a8, p, i, k, c, c, N(V.c2 << 1), h, h);
  bprintf(o, "static const char *const %s[%u];\nstatic const unsigned long %s[%u], %s[4];\n", t, V.table.n, id('Q', 1), V.code.n + 1, id('q', 0));
  const char *q0 = id('q', 1), *q1 = id('q', 2), *q2 = id('q', 3), *q3 = id('q', 4);
  bprintf(o, "#define %s %s += %s, %s = (%s << 13 | %s >> 51) ^ %s, %s = %s << 32 | %s >> 32, %s += %s, %s = (%s << 16 | %s >> 48) ^ %s, "
          "%s += %s, %s = (%s << 21 | %s >> 43) ^ %s, %s += %s, %s = (%s << 17 | %s >> 47) ^ %s, %s = %s << 32 | %s >> 32;\n", id('L', 0),
          q0, q1, q1, q1, q1, q0, q0, q0, q0, q2, q3, q3, q3, q3, q2, q0, q3, q3, q3, q3, q0, q2, q1, q1, q1, q1, q2, q2, q2, q2);
  for (u32 hot = 0; hot < 2; hot++) {
    const char *rd = id('L', 0), *salt = d, *a = id('t', 0), *b = id('t', 1), *w = id('t', 2);
    bprintf(o, "static __attribute__((unused)) %s %s %s(%s %s, %s %s, %s %s, %s %s, %s %s, %s %s, %s %s, %s %s) {\n", guard_code(M),
            id('C', 0), id('X', hot), u, p, u, k, u, x, u, n, u, salt, u, l, u, f, u, e);
    if (hot) bprintf(o, "  %s = (%s ^ %s) * %#llxul, %s ^= %s >> 32, %s *= %#llxul;\n  const %s %s = %s ^ %s >> 29, %s = %s * %#llxul, %s = (%s >> 23 | %s << 41) * %#llxul;\n",
                     x, x, salt, N(V.c3), x, x, x, N(V.c4), u, a, x, x, b, x, N(V.c1), w, x, x, N(V.c2));
    else {
      bprintf(o, "  %s %s = %s ^ %#llxul, %s = %s * %#llxul, %s = %#llxul ^ %s, %s = %#llxul ^ %s;\n  %s %s %s ^= %s, %s ^= 255;\n", u, q0, salt, N(V.c1),
              q1, salt, N(V.c2), q2, N(V.c3), salt, q3, N(V.c4), x, rd, rd, q0, x, q2);
      const char *out[] = {a, b, w};
      for (u32 z = 0; z < 3; z++) {
        for (u32 y = 0; y < (z ? 2 : 4); y++) bprintf(o, "  %s\n", rd);
        bprintf(o, "  const %s %s = %s ^ %s ^ %s ^ %s;\n", u, out[z], q0, q1, q2, q3);
      }
    }
    bprintf(o, "  for (%s %s = %s;; %s++) {\n    %s &= (1ul << (%s & 31)) - 1;\n    const %s *%s = (const %s *)%s + %s * 4;\n", u, i, a, i, i, n, a8, h, a8, p, i);
    bprintf(o, "    const %s %s = %s[3] ^ %s(%s, %s * 4 + 3);\n    if (!(%s >> 32 & 1)) return (%s){%s, %s, %s};\n", u, j, h, id('k', 0), k, i, j,
            id('C', 0), l, f, e);
    bprintf(o, "    if ((%s[0] ^ %s(%s, %s * 4)) == %s) return (%s){%s[2] ^ %s ^ %s(%s, %s * 4 + 2), %s, %s[1] ^ %s ^ %s(%s, %s * 4 + 1)};\n  }\n}\n",
            h, id('k', 0), k, i, a, id('C', 0), h, w, id('k', 0), k, i, j, h, b, id('k', 0), k, i);
  }
  const char *w0 = id('t', 0), *w1 = id('t', 1), *fr = id('t', 2), *si = id('t', 3), *a = id('t', 4), *m0 = id('t', 5);
  bprintf(o, "static __attribute__((noinline, unused)) %s void %s(%s *%s, %s %s, %s %s, %s %s, %s %s, %s %s, %s %s, %s %s, %s %s, %s %s) {\n",
          guard_code(M), id('I', 0), u, r, u, p, u, k, u, d, u, n, u, w0, u, e, u, l, u, f, u, si);
  bprintf(o, "  %s %s[(%s >> 32) + 2], %s = 0;\n  %s *%s = (%s *)(((%s)%s + 15) & ~15ul) + (unsigned)%s;\n", u, fr, si, w1, u, m0, u, u, fr, si);
  bprintf(o, "  __builtin_memset(%s, 0, ((%s >> 32) - (unsigned)%s) * sizeof *%s);\n", m0, si, si, m0);
  bprintf(o, "  for (; %s < %s; %s++) {\n    const %s *%s = (const %s *)%s + %s * 3;\n    const %s %s = %s[0] ^ %s(%s, %s * 3);\n", w1, n, w1, a8, h, a8,
          p, w1, u, a, h, id('k', 0), k, w1);
  bprintf(o, "    %s[%s >> 16 & 65535] = %s[%s & 65535] * (%s[1] ^ %s(%s, %s * 3 + 1)) + (%s[2] ^ %s(%s, %s * 3 + 2));\n  }\n", m0, a, r, a, h,
          id('k', 0), k, w1, h, id('k', 0), k, w1);
  bprintf(o, "  const %s %s = %s * %#llxul;\n  %s(%s[%s & 65535] - (%s >> 16 & 0x7fffffff), %s, %s + %s - %s, %s, %s + %s + %s * %s[%s >> 47 & 3], %s);\n",
          u, g, d, N(V.c3 | 1), id('j', 1), t, l, l, m0, p, f, g, g, k, e, d, id('q', 0), l, d);
  bprintf(o, "  for (; %s < %s + %s; %s++) {\n    const %s *%s = (const %s *)%s + %s * 3;\n    const %s %s = %s[0] ^ %s(%s, %s * 3);\n", w1, n, w0, w1, a8, h,
          a8, p, w1, u, a, h, id('k', 0), k, w1);
  bprintf(o, "    %s[%s >> 16 & 65535] = %s[%s & 65535] * (%s[1] ^ %s(%s, %s * 3 + 1)) + (%s[2] ^ %s(%s, %s * 3 + 2));\n  }\n}\n", r, a, m0, a, h,
          id('k', 0), k, w1, h, id('k', 0), k, w1);
}

static void start_text(Buf *o) {
  const char *u = id('U', 0), *x = id('x', 0), *n = id('n', 0), *p = id('P', 0), *k = id('K', 0), *l = id('l', 0), *g = id('g', 0), *f = id('f', 0);
  u64 value = 0;
  const char *check = guard_key(M, &value);
  bprintf(o, "static __attribute__((noinline, unused)) %s void %s(unsigned long *%s, unsigned long %s, unsigned long %s) {\n", guard_code(M), V.go,
          id('R', 0), x, n);
  bprintf(o, "  __asm__(\"\" : \"+r\"(%s));\n  %s %s = %s(%s) - %#llxul, %s, %s;\n", n, u, k, check, x, N(value), p, l);
  bprintf(o, "  %s = %s * %#llxul;\n  %s += %s[%s * 3] ^ %s(%#llxul, %s * 3), %s = %s[%s * 3 + 1] ^ %s(%#llxul, %s * 3 + 1), %s = %s[%s * 3 + 2] ^ %s(%#llxul, %s * 3 + 2);\n",
          x, x, N(V.c4 | 1), k, id('Q', 2), n, id('k', 0), N(V.tag), n, l, id('Q', 2), n, id('k', 0), N(V.tag), n, p, id('Q', 2), n, id('k', 0),
          N(V.tag), n);
  bprintf(o, "  const %s %s = (%s ^ %s >> 23) * %#llxul, %s = (%s)%s + %s;\n", u, g, x, x, N(V.c1), f, u, id('Q', 1), p);
  bprintf(o, "  %s(%s[%s & 65535] - (%s >> 16 & 0x7fffffff), %s, %s - %s, %s, %s + %s * %s[%s >> 47 & 3], %s);\n}\n", id('j', 1), id('T', 0), l, l,
          id('R', 0), f, g, g, k, x, id('q', 0), l, x);
}

static u32 door_index(const Unit *u) {
  u32 at = V.door.n / 3;
  const Blk *q = u->blk.p;
  u64 w[3] = {q->key, door(q), q->at * 8};
  for (u32 k = 0; k < 3; k++) vpush(V.door, w[k] ^ spread(V.tag, at * 3 + k));
  return at;
}

static void put_words(Buf *o, const char *name, const u64 *w, u32 n) {
  bprintf(o, "static const %s unsigned long %s[%u] = {", guard_data(M), name, n);
  for (u32 k = 0; k < n; k++) bprintf(o, "%#llx%s", N(w[k]), k + 1 < n ? k % 8 == 7 ? ",\n" : "," : "};\n");
}

static void stub(Unit *u) {
  Fn *f = u->f;
  const Sig *g = M->sig.p + f->sig;
  Buf *o = &f->body;
  const char *fr = hard_ident(M), *t = hard_ident(M), *z = hard_ident(M);
  u32 mem = u->mem / 8;
  bprintf(o, "unsigned long %s[%u] __attribute__((aligned(16)));", fr, u->frame);
  bprintf(o, " __builtin_memset(%s + %u, 0, %u);", fr, mem, u->regs * 8);
  if (g->ret.agg) bprintf(o, " %s %s;", slot_name(&g->ret), z);
  for (u32 k = 0; k < g->narg; k++) {
    const Slot *s = g->arg + k;
    u32 at = u->first.p[k], end = k + 1 < g->narg ? u->first.p[k + 1] : u->param.n - (u->hidden != 0);
    bool used = false;
    for (u32 p = at; p < end; p++) used |= u->val.p[u->param.p[p]].slot != NONE;
    if (!used) continue;
    const Val *v = u->val.p + u->param.p[at];
    if (s->agg || is_int(s->ty)) {
      bprintf(o, " %s[%u] = (unsigned long)%s(%s) * %lluul + %lluul;", fr, mem + v->slot, s->agg ? "&" : "", f->param[k], N(v->a), N(v->b));
      continue;
    }
    u32 size = s->ty == T_NAT ? M->ct.p[s->ct].size : s->ty == T_I128 ? 16 : s->ty == T_F64 ? 8 : 4;
    bprintf(o, " { unsigned long %s[%u] = {0}; __builtin_memcpy(%s, &(%s), %u);", t, (size + 15) / 16 * 2, t, f->param[k], size);
    for (u32 p = at, w = 0; p < end; p++) {
      v = u->val.p + u->param.p[p];
      for (u32 j = 0; j < (v->cls == C_VEC ? 2u : 1u); j++, w++)
        if (v->slot != NONE) bprintf(o, " %s[%u] = %s[%u] * %lluul + %lluul;", fr, mem + v->slot + j, t, w, N(v->a), N(j ? v->b2 : v->b));
    }
    bputs(o, " }");
  }
  const Val *h = u->val.p + u->hidden;
  if (u->hidden && h->slot != NONE) bprintf(o, " %s[%u] = (unsigned long)&%s * %lluul + %lluul;", fr, mem + h->slot, z, N(h->a), N(h->b));
  bprintf(o, " %s(%s + %u, (unsigned long)%s, %u);", V.go, fr, mem, fr, door_index(u));
  if (g->ret.agg) bprintf(o, " return %s;", z);
  else if (u->ret.n) {
    const Val *v = u->val.p + u->ret.p[0];
    if (v->slot == NONE) { bputs(o, " __builtin_trap();"); return; }
    if (is_int(g->ret.ty)) {
      bprintf(o, " return (%s)((%s[%u] - %lluul) * %lluul);", slot_name(&g->ret), fr, mem + v->slot, N(v->b), N(inverse(v->a)));
      return;
    }
    u32 size = g->ret.ty == T_NAT ? M->ct.p[g->ret.ct].size : g->ret.ty == T_I128 ? 16 : g->ret.ty == T_F64 ? 8 : 4, w = 0;
    bprintf(o, " %s %s; unsigned long %s[%u];", slot_name(&g->ret), z, t, (size + 15) / 16 * 2);
    for (u32 p = 0; p < u->ret.n; p++) {
      v = u->val.p + u->ret.p[p];
      for (u32 j = 0; j < (v->cls == C_VEC ? 2u : 1u); j++, w++)
        bprintf(o, " %s[%u] = (%s[%u] - %lluul) * %lluul;", t, w, fr, mem + v->slot + j, N(j ? v->b2 : v->b), N(inverse(v->a)));
    }
    bprintf(o, " __builtin_memcpy(&%s, %s, %u); return %s;", z, t, size, z);
  }
}

static u32 table_add(u32 shape, u32 sym) {
  vpush(V.table, ((Entry){shape, sym, 0, 1 + rng(&R) % 0x7ffffffe}));
  return V.table.n - 1;
}

void vm_build(Module *m) {
  M = m, rng_seed(&R, m->opt.seed, "machine");
  memset(&V, 0, sizeof V), G.shape.n = 0;
  if (G.map.n) memset(G.map.slot, 0, G.map.n * sizeof *G.map.slot);
  V.c1 = rng(&R) | 1, V.c2 = rng(&R) | 1, V.c3 = rng(&R) | 1, V.c4 = rng(&R) | 1, V.tag = rng(&R) | 1, V.s1 = 24 + rng_below(&R, 16);
  for (u32 k = 0; k < FLAVOURS; k++) V.m[k] = rng(&R) | 1;
  for (u32 k = 0; k < 5; k++) V.arg[k] = k;
  for (u32 k = 4; k; k--) {
    u32 j = rng_below(&R, k + 1), t = V.arg[k];
    V.arg[k] = V.arg[j], V.arg[j] = t;
  }
  bool any = false;
  for (u32 k = 0; k < m->fn.n; k++) {
    Fn *f = m->fn.p + k;
    bool on = f->level >= L_BALANCED && f->blk.n && !(f->flags & FN_GONE);
    vpush(V.unit, ((Unit){.f = f, .on = on})), any |= on;
    if (!on && f->level >= L_BALANCED) f->level = L_NONE;
  }
  if (!any) return;
  for (u32 k = 0; k < m->fn.n; k++) {
    const Fn *f = m->fn.p + k;
    if (V.unit.p[k].on) continue;
    for (u32 b = 0; b < f->blk.n; b++) for (u32 j = 0; j < f->blk.p[b].ins.n; j++) {
      const Ins *i = f->ins.p + f->blk.p[b].ins.p[j];
      if (i->op != OP_CALL && i->op != OP_ADDR) continue;
      u32 to = m->sym.p[i->sym].fn;
      if (to != NONE) V.unit.p[to].stub = true;
    }
  }
  V.go = hard_ident(m);
  bprintf(&m->head, "static void %s(unsigned long *, unsigned long, unsigned long);\n", V.go);
  for (u32 k = 0; k < V.unit.n; k++) if (V.unit.p[k].on) opt_clean(m, V.unit.p[k].f), opt_split(m, V.unit.p[k].f), prepare(V.unit.p + k);
  for (u32 k = 0; k < V.unit.n; k++) if (V.unit.p[k].on) {
    Unit *u = V.unit.p + k;
    lower_unit(u);
    for (u32 b = 0; b < u->blk.n; b++) if (!u->blk.p[b].gone) while (!acyclic(u->blk.p + b));
    drop_unused(), fit();
    for (u32 b = 0; b < u->blk.n; b++) if (!u->blk.p[b].gone) schedule(b), vpush(V.order, k), vpush(V.order, b);
    allocate(u);
  }
  for (u32 k = 0; k < FLAVOURS; k++) entry_shape(k), V.enter[k] = shape_find(0, true), G.shape.p[V.enter[k]].count = 1;
  for (u32 k = 0; k < G.shape.n; k++) dress(G.shape.p + k), G.shape.p[k].id = table_add(k, NONE);
  for (u32 k = 0; k < m->sym.n; k++) vpush(V.of_sym, NONE);
  for (u32 k = 0; k < V.unit.n; k++) for (u32 j = 0; j < V.unit.p[k].node.n; j++) {
    const Node *n = V.unit.p[k].node.p + j;
    if (n->kind == N_SYM && V.of_sym.p[n->sym] == NONE) V.of_sym.p[n->sym] = table_add(NONE, n->sym);
  }
  if (V.table.n > 65535) die("too many handlers");
  VecU mix = {0};
  for (u32 k = 0; k < V.table.n; k++) vpush(mix, k);
  for (u32 k = V.table.n; k-- > 1;) {
    u32 j = rng_below(&R, k + 1), t = mix.p[k];
    mix.p[k] = mix.p[j], mix.p[j] = t;
  }
  for (u32 k = 0; k < V.table.n; k++) V.table.p[k].slot = mix.p[k];
  for (u32 k = V.order.n / 2; k-- > 1;) for (u32 j = rng_below(&R, k + 1), z = 0; z < 2; z++) {
    u32 t = V.order.p[2 * k + z];
    V.order.p[2 * k + z] = V.order.p[2 * j + z], V.order.p[2 * j + z] = t;
  }
  u32 at = 0;
  for (u32 k = 0; k < V.order.n; k += 2) {
    U = V.unit.p + V.order.p[k];
    Blk *q = U->blk.p + V.order.p[k + 1];
    q->at = at, q->words = q->hot ? 0 : G.shape.p[V.enter[q->flavour]].stored;
    for (u32 j = 0; j < q->group.n; j++) {
      Group *g = q->group.p + j;
      g->at = q->words, g->extra = extra(U->node.p + vend(g->n)), q->words += G.shape.p[g->shape].stored + g->extra;
    }
    at += q->words;
  }
  for (u32 k = 0; k < at; k++) vpush(V.code, 0);
  for (u32 k = 0; k < V.unit.n; k++) if (V.unit.p[k].on) {
    Unit *u = U = V.unit.p + k;
    VecU order = {0};
    order_blocks(u->f, &order);
    for (u32 j = 0; j < order.n; j++) {
      Blk *q = u->blk.p + order.p[j];
      if (q->gone) continue;
      const Shape *e = q->hot ? NULL : G.shape.p + V.enter[q->flavour];
      u64 key = q->key + (e ? e->step : 0);
      V.code.n = q->at + (e ? e->stored : 0);
      for (u32 g = 0; g < q->group.n; g++) fill(u, q, g, key), key += G.shape.p[q->group.p[g].shape].step;
      if (!e) continue;
      u32 body = q->words - e->stored;
      u64 w[2] = {(land(q->group.p[0].shape, 0) & ~(~0ull << 47)) | (u64)MIN(body, 65535) << 47,
        mac(V.code.p + q->at + e->stored, MIN(body, 65535), q->key)};
      for (u32 z = 0; z < 2; z++) V.code.p[q->at + e->pos[z]] = w[z] ^ stream(e, q->key, z);
    }
    free(order.p);
  }
  V.code.n = at;
  for (u32 k = 0; k < V.unit.n; k++) if (V.unit.p[k].on) {
    Unit *u = V.unit.p + k;
    if (u->stub || !(u->f->flags & FN_INTERNAL) || V.of_sym.p[u->f->sym] != NONE) stub(u);
    else bputs(&u->f->body, "__builtin_trap();");
  }
  Buf *o = &m->tail;
  const char *stop = guard_stop(m);
  while (!V.name['Q'].n) vpush(V.name['Q'], stop);
  helpers(o);
  if (!V.door.n) vpush(V.door, rng(&R));
  put_words(o, id('Q', 2), V.door.p, V.door.n);
  put_words(o, id('q', 0), V.m, FLAVOURS);
  start_text(o);
  for (u32 k = 0; k < G.shape.n; k++) bprintf(o, "static %s %s(%s);\n", id('a', 0), G.shape.p[k].name, id('a', 1));
  const Entry **slot = xalloc(NULL, V.table.n * sizeof *slot);
  for (u32 k = 0; k < V.table.n; k++) slot[V.table.p[k].slot] = V.table.p + k;
  bprintf(o, "static const char *const %s[%u] = {\n", id('T', 0), V.table.n);
  for (u32 k = 0; k < V.table.n; k++) {
    const Entry *e = slot[k];
    if (e->shape != NONE) bprintf(o, "(const char *)%s + %llu,\n", G.shape.p[e->shape].name, N(e->key));
    else bprintf(o, "(const char *)%s%s + %llu,\n", m->sym.p[e->sym].kind == SYM_FUNC ? "" : "&", m->sym.p[e->sym].name, N(e->key));
  }
  bputs(o, "};\n");
  vpush(V.code, rng(&R)), put_words(o, id('Q', 1), V.code.p, V.code.n);
  for (u32 k = 0; k < G.shape.n; k++) handler(G.shape.p + k, o);
  free(slot);
  if (m->opt.stats) {
    u32 groups = 0;
    double steps = 0, weight = 0;
    for (u32 k = 0; k < G.shape.n; k++) groups += G.shape.p[k].count, steps += G.shape.p[k].heat;
    for (u32 k = 0; k < V.order.n; k += 2) weight += V.unit.p[V.order.p[k]].blk.p[V.order.p[k + 1]].freq;
    fprintf(stderr, "vm: %u handlers, %u table entries, %u instructions in %u blocks, %u bytecode bytes, %.2f dispatches per block\n", G.shape.n,
            V.table.n, groups, V.order.n / 2, V.code.n * 8, weight > 0 ? steps / weight : 0);
  }
}
