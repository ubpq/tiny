#include "strip.h"
#include "guard.h"
#include "hard.h"

typedef struct { u8 ty; u64 lo, hi; u32 value; } Word;
typedef struct { const char *name, *shape; u32 *at; u64 *odd, step; } Handler;
typedef struct { u32 from, to, code; } Exit;
typedef struct { u8 ty; u32 ct, off; u64 mask[2]; } Cell;
typedef struct Ring Ring;
typedef struct { u32 v; Ring *ring; } Item;
typedef Vec(Item) Line;
struct Ring { VecU phi, first, next; u32 go, again, code; Line body; };
typedef struct {
  Fn f;
  Vec(Word) word;
  Vec(Exit) exit;
  Vec(Cell) state, out;
  VecU value;
  u32 block, at, scratch, again, budget;
  Line line;
  bool flat;
} Nest;

static Module *M;
static Rng R;
static Vec(Handler) Known;
static Vec(const char *) Names;
static const char *Mix;
static u64 Mul[2];
static u32 Call, Pointer;

static u32 ctype(const char *name, u32 size) {
  for (u32 k = 0; k < M->ct.n; k++) if (!strcmp(M->ct.p[k].name, name)) return k;
  vpush(M->ct, ((Ctype){name, size, size}));
  return M->ct.n - 1;
}

static void start(Module *m) {
  if (M == m) return;
  M = m, rng_seed(&R, m->opt.seed, "strips"), Known.n = Names.n = 0;
  Mix = hard_ident(m), Mul[0] = rng(&R) | 1, Mul[1] = rng(&R) | 1;
  const char *x = hard_ident(m);
  bprintf(&m->head, "static __inline__ __attribute__((always_inline)) unsigned long %s(unsigned long %s) {\n"
    "  %s ^= %s >> 32, %s *= %#llxul, %s ^= %s >> 29, %s *= %#llxul;\n  return %s ^ %s >> 32;\n}\n",
    Mix, x, x, x, x, (unsigned long long)Mul[0], x, x, x, (unsigned long long)Mul[1], x, x);
  Slot *arg = xalloc(NULL, 3 * sizeof *arg);
  Pointer = ctype("char *", 8);
  arg[0] = arg[1] = (Slot){T_PTR, false, Pointer}, arg[2] = (Slot){T_I64, false, ctype("unsigned long", 8)};
  vpush(m->sig, ((Sig){{T_I32, false, ctype("unsigned", 4)}, arg, 3, false}));
  Call = m->sig.n - 1;
}

static u64 mix(u64 x) {
  x ^= x >> 32, x *= Mul[0], x ^= x >> 29, x *= Mul[1];
  return x ^ x >> 32;
}

static u32 put(Fn *f, VecU *l, Ins i) {
  u32 v = ir_new(f, i);
  vpush(*l, v);
  return v;
}

static u32 num(Fn *f, VecU *l, u8 ty, u64 v) { return put(f, l, (Ins){.op = OP_CONST, .ty = ty, .imm = v}); }

static u32 one(Fn *f, VecU *l, u8 op, u8 ty, u32 a) { return put(f, l, (Ins){.op = op, .ty = ty, .a = a}); }

static u32 two(Fn *f, VecU *l, u8 op, u8 ty, u32 a, u32 b) { return put(f, l, (Ins){.op = op, .ty = ty, .a = a, .b = b}); }

static u32 offset(Fn *f, VecU *l, u32 base, u32 off) { return two(f, l, OP_PADD, T_PTR, base, num(f, l, T_I64, off)); }

static u32 to_word(Fn *f, VecU *l, u32 v) {
  u8 ty = f->ins.p[v].ty;
  if (ty == T_I64) return v;
  if (ty == T_PTR) return one(f, l, OP_P2I, T_I64, v);
  if (ty == T_F64) return one(f, l, OP_BITCAST, T_I64, v);
  return one(f, l, OP_ZEXT, T_I64, ty == T_F32 ? one(f, l, OP_BITCAST, T_I32, v) : v);
}

static u32 from_word(Fn *f, VecU *l, u32 w, u8 ty) {
  if (ty == T_I64) return w;
  if (ty == T_PTR) return one(f, l, OP_I2P, T_PTR, w);
  if (ty == T_F64) return one(f, l, OP_BITCAST, T_F64, w);
  return ty == T_F32 ? one(f, l, OP_BITCAST, T_F32, one(f, l, OP_TRUNC, T_I32, w)) : one(f, l, OP_TRUNC, ty, w);
}

static Cell cell_new(u8 ty, u32 ct, u32 *size) {
  u32 align = ty == T_NAT ? MAX(M->ct.p[ct].align, 8) : 8, bytes = ty == T_NAT ? M->ct.p[ct].size : ty == T_I128 ? 16 : 8;
  Cell c = {ty, ct, (*size + align - 1) / align * align, {rng(&R), rng(&R)}};
  *size = c.off + (bytes + 7) / 8 * 8;
  return c;
}

static void cell_store(Fn *f, VecU *l, u32 base, const Cell *c, u32 v) {
  if (c->ty == T_NAT) { put(f, l, (Ins){.op = OP_STORE, .a = offset(f, l, base, c->off), .b = v, .align = 8}); return; }
  u32 w[2] = {c->ty == T_I128 ? one(f, l, OP_TRUNC, T_I64, v) : to_word(f, l, v), 0};
  if (c->ty == T_I128) w[1] = one(f, l, OP_TRUNC, T_I64, two(f, l, OP_LSHR, T_I128, v, num(f, l, T_I128, 64)));
  for (u32 k = 0; k < 2 && w[k]; k++) {
    u32 e = two(f, l, OP_ADD, T_I64, w[k], num(f, l, T_I64, c->mask[k]));
    put(f, l, (Ins){.op = OP_STORE, .a = offset(f, l, base, c->off + 8 * k), .b = e, .align = 8});
  }
}

static u32 cell_load(Fn *f, VecU *l, u32 base, const Cell *c) {
  if (c->ty == T_NAT) return put(f, l, (Ins){.op = OP_LOAD, .ty = T_NAT, .ct = c->ct, .a = offset(f, l, base, c->off), .align = 8});
  u32 w[2];
  for (u32 k = 0; k < (c->ty == T_I128 ? 2 : 1); k++) {
    u32 e = put(f, l, (Ins){.op = OP_LOAD, .ty = T_I64, .a = offset(f, l, base, c->off + 8 * k), .align = 8});
    w[k] = two(f, l, OP_SUB, T_I64, e, num(f, l, T_I64, c->mask[k]));
  }
  if (c->ty != T_I128) return from_word(f, l, w[0], c->ty);
  u32 hi = one(f, l, OP_ZEXT, T_I128, w[1]), lo = one(f, l, OP_ZEXT, T_I128, w[0]);
  return two(f, l, OP_OR, T_I128, two(f, l, OP_SHL, T_I128, hi, num(f, l, T_I128, 64)), lo);
}

static bool *dominators(Fn *f) {
  size_t n = f->blk.n;
  bool *d = xalloc(NULL, n * n), *row = xalloc(NULL, n);
  memset(d, 1, n * n), memset(d, 0, n), d[0] = true, ir_preds(f);
  for (bool again = true; again;) {
    again = false;
    for (u32 b = 1; b < n; b++) {
      const VecU *p = &f->blk.p[b].pred;
      memset(row, p->n != 0, n);
      for (u32 k = 0; k < p->n; k++) for (u32 j = 0; j < n; j++) row[j] &= d[p->p[k] * n + j];
      row[b] = true;
      if (memcmp(row, d + b * n, n)) memcpy(d + b * n, row, n), again = true;
    }
  }
  free(row);
  return d;
}

static u32 **Use;
static u32 UseCap;

static u32 uses(Fn *f, u32 v) {
  u32 n = ir_uses(f, f->ins.p + v, Use, UseCap);
  if (n > UseCap) UseCap = 2 * n, Use = xalloc(Use, UseCap * sizeof *Use), ir_uses(f, f->ins.p + v, Use, n);
  return n;
}

typedef struct { Fn *f; Nest *g; bool *in; u32 *home, *map, n, io, size; VecU store, load, entry; } Cut;

static u32 pass(Cut *c, u32 v, Cell *e) {
  *e = cell_new(c->f->ins.p[v].ty, c->f->ins.p[v].ct, &c->size);
  cell_store(c->f, &c->store, c->io, e, v);
  return cell_load(&c->g->f, &c->entry, 1, e);
}

static u32 take(Cut *c, u32 v) {
  if (v < c->n && c->map[v]) return c->map[v];
  Cell e;
  u32 x = c->f->ins.p[v].op == OP_CONST ? put(&c->g->f, &c->entry, c->f->ins.p[v]) : pass(c, v, &e);
  if (v < c->n) c->map[v] = x;
  return x;
}

static u32 exit_of(Nest *g, u32 from, u32 to) {
  for (u32 k = 0; k < g->exit.n; k++) if (g->exit.p[k].from == from && g->exit.p[k].to == to) return k;
  vpush(g->exit, ((Exit){from, to, (u32)rng(&R)}));
  return g->exit.n - 1;
}

static u32 initial(Cut *c, Ins phi, VecU *phis) {
  Fn *f = c->f;
  VecU pair = {0};
  bool same = true;
  for (u32 k = 0; k < phi.nlist; k += 2) if (!c->in[f->pool.p[phi.list + k]]) {
    vpush(pair, f->pool.p[phi.list + k]), vpush(pair, f->pool.p[phi.list + k + 1]);
    same &= pair.p[pair.n - 1] == pair.p[1];
  }
  u32 v = pair.p[1];
  if (!same) phi.list = ir_list(f, pair.p, pair.n), phi.nlist = pair.n, v = put(f, phis, phi);
  free(pair.p);
  return v;
}

static Nest *outline(Fn *f, const VecU *blocks, u32 head, u32 io, bool flat, u32 *size) {
  u32 nb = f->blk.n, nv = f->ins.n, *at = xalloc(NULL, nb * sizeof *at), *out = xalloc(NULL, nv * sizeof *out);
  Nest *g = xalloc(NULL, sizeof *g);
  Fn *h = &g->f;
  memset(g, 0, sizeof *g), h->name = f->name, h->level = f->level;
  Cut c = {.f = f, .g = g, .in = xalloc(NULL, nb), .home = xalloc(NULL, nv * sizeof(u32)), .map = xalloc(NULL, nv * sizeof(u32)), .n = nv, .io = io};
  VecU order = {0}, phis = {0}, outs = {0}, list = {0};
  g->flat = flat;
  memset(c.in, 0, nb), memset(c.map, 0, nv * sizeof *c.map), memset(c.home, 255, nv * sizeof *c.home), memset(out, 0, nv * sizeof *out);
  for (u32 k = 0; k < blocks->n; k++) c.in[blocks->p[k]] = true;
  vpush(order, head);
  for (u32 b = 0; b < nb; b++) if (c.in[b] && b != head) vpush(order, b);
  u32 first = order.n + 1;
  put(h, &c.entry, (Ins){.op = OP_PARAM, .ty = T_PTR});
  for (u32 k = 0; k <= order.n; k++) vpush(h->blk, ((Block){.loop = NONE}));
  for (u32 k = 0; k < order.n; k++) {
    const VecU *l = &f->blk.p[order.p[k]].ins;
    at[order.p[k]] = k + 1;
    for (u32 j = 0; j < l->n; j++) c.home[l->p[j]] = order.p[k], c.map[l->p[j]] = ir_add(h, k + 1, f->ins.p[l->p[j]]);
  }
  for (u32 k = 0; k < order.n; k++) for (u32 j = 0; j < f->blk.p[order.p[k]].ins.n; j++) {
    u32 v = f->blk.p[order.p[k]].ins.p[j];
    Ins i = f->ins.p[v];
    list.n = 0;
    if (i.op == OP_PHI) {
      if (!k) {
        u32 x = initial(&c, i, &phis);
        Cell e;
        x = flat ? pass(&c, x, &e) : take(&c, x);
        vpush(list, 0), vpush(list, x);
        if (flat) vpush(g->state, e);
      }
      for (u32 q = 0; q < i.nlist; q += 2) if (c.in[f->pool.p[i.list + q]]) {
        u32 x = take(&c, f->pool.p[i.list + q + 1]);
        vpush(list, at[f->pool.p[i.list + q]]), vpush(list, x);
      }
    } else {
      if (i.a) i.a = take(&c, i.a);
      if (i.b) i.b = take(&c, i.b);
      if (i.c) i.c = take(&c, i.c);
      if (i.op != OP_SWITCH) for (u32 q = 0; q < i.nlist; q++) { u32 x = take(&c, f->pool.p[i.list + q]); vpush(list, x); }
      else for (u32 q = 0; q < i.nlist; q += 2) {
        u32 to = f->pool.p[i.list + q + 1];
        vpush(list, h->cases.n), vpush(h->cases, f->cases.p[f->pool.p[i.list + q]]);
        vpush(list, c.in[to] ? at[to] : first + exit_of(g, order.p[k], to));
      }
    }
    if (op_is_term(i.op) && i.op != OP_UNREACHABLE) for (u32 q = 0; q < (i.op == OP_BR ? 2u : 1u); q++)
      i.t[q] = c.in[i.t[q]] ? at[i.t[q]] : first + exit_of(g, order.p[k], i.t[q]);
    i.list = ir_list(h, list.p, list.n), i.nlist = list.n;
    h->ins.p[c.map[v]] = i;
  }
  put(h, &c.entry, (Ins){.op = OP_JMP, .t = {1}});
  h->blk.p[0].ins = c.entry;
  for (u32 b = 0; b < nb; b++) for (u32 j = 0; !c.in[b] && j < f->blk.p[b].ins.n; j++)
    for (u32 n = uses(f, f->blk.p[b].ins.p[j]), q = 0; q < n; q++)
      if (c.home[*Use[q]] != NONE && !out[*Use[q]]) out[*Use[q]] = 1, vpush(outs, *Use[q]);
  for (u32 k = 0; k < outs.n; k++) { Cell x = cell_new(f->ins.p[outs.p[k]].ty, f->ins.p[outs.p[k]].ct, &c.size); vpush(g->out, x), vpush(g->value, c.map[outs.p[k]]); }
  for (u32 k = 0; k < g->exit.n; k++) vpush(h->blk, ((Block){.loop = NONE})), ir_add(h, first + k, (Ins){.op = OP_RET});
  bool *dom = dominators(h);
  for (u32 k = 0; k < g->exit.n; k++) {
    VecU l = {0};
    for (u32 j = 0; j < outs.n; j++)
      if (dom[(size_t)at[g->exit.p[k].from] * h->blk.n + at[c.home[outs.p[j]]]]) cell_store(h, &l, 1, g->out.p + j, c.map[outs.p[j]]);
    u32 r = h->blk.p[first + k].ins.p[0], x = num(h, &l, T_I32, g->exit.p[k].code);
    h->ins.p[r].a = x, vpush(l, r);
    free(h->blk.p[first + k].ins.p), h->blk.p[first + k].ins = l;
  }

  list.n = 0;
  for (u32 k = 0; k < outs.n; k++) out[outs.p[k]] = cell_load(f, &c.load, io, g->out.p + k);
  for (u32 k = 0; k < g->exit.n; k++) {
    u32 e = f->blk.n, to = g->exit.p[k].to;
    vpush(f->blk, ((Block){.loop = NONE})), ir_add(f, e, (Ins){.op = OP_JMP, .t = {to}});
    if (k + 1 < g->exit.n) vpush(list, f->cases.n), vpush(f->cases, g->exit.p[k].code), vpush(list, e);
    for (u32 q = 0; q < f->blk.p[to].ins.n && f->ins.p[f->blk.p[to].ins.p[q]].op == OP_PHI; q++) {
      const Ins *i = f->ins.p + f->blk.p[to].ins.p[q];
      for (u32 z = 0; z < i->nlist; z += 2) if (f->pool.p[i->list + z] == g->exit.p[k].from) f->pool.p[i->list + z] = e;
    }
  }
  for (u32 b = 0; b < nb; b++) for (u32 j = 0; !c.in[b] && j < f->blk.p[b].ins.n; j++)
    for (u32 n = uses(f, f->blk.p[b].ins.p[j]), q = 0; q < n; q++) if (*Use[q] < nv && out[*Use[q]]) *Use[q] = out[*Use[q]];
  for (u32 k = 0; k < order.n; k++) {
    f->blk.p[order.p[k]].ins.n = 0;
    if (k) ir_add(f, order.p[k], (Ins){.op = OP_UNREACHABLE});
  }
  VecU *l = &f->blk.p[head].ins;
  for (u32 k = 0; k < phis.n; k++) vpush(*l, phis.p[k]);
  for (u32 k = 0; k < c.store.n; k++) vpush(*l, c.store.p[k]);
  if (flat) {
    u32 b = f->blk.n;
    vpush(f->blk, ((Block){.loop = NONE})), vpush(f->blk, ((Block){.loop = NONE}));
    ir_add(f, head, (Ins){.op = OP_JMP, .t = {b}});
    g->again = (u32)rng(&R), g->scratch = (c.size + 15) / 16 * 16, c.size = g->scratch + 64;
    ir_add(f, b, (Ins){.op = OP_BR, .t = {b, b + 1}, .flags = IF_LIKELY});
    head = b, l = &f->blk.p[b + 1].ins;
  }
  g->block = head, g->at = flat ? 0 : l->n;
  for (u32 k = 0; k < c.load.n; k++) vpush(*l, c.load.p[k]);
  u32 last = f->blk.n - 1 - (flat ? 2 : 0);
  Ins go = {.op = OP_JMP, .t = {last}};
  if (g->exit.n > 1) go.op = OP_SWITCH, go.list = ir_list(f, list.p, list.n), go.nlist = list.n;
  put(f, &f->blk.p[flat ? g->block + 1 : head].ins, go);
  *size = MAX(*size, c.size);
  free(at), free(out), free(dom), free(c.in), free(c.home), free(c.map), free(c.store.p), free(c.load.p);
  free(order.p), free(phis.p), free(outs.p), free(list.p);
  return g;
}

static u32 word(Nest *g, u8 ty, u64 lo, u64 hi) {
  for (u32 k = 0; k < g->word.n; k++) if (g->word.p[k].ty == ty && g->word.p[k].lo == lo && g->word.p[k].hi == hi) return g->word.p[k].value;
  u32 v = ir_new(&g->f, (Ins){.op = OP_PARAM, .ty = ty, .imm = g->word.n + 1});
  vpush(g->word, ((Word){ty, lo, hi, v}));
  return v;
}

static void hide_numbers(Nest *g) {
  Fn *f = &g->f;
  u32 nv = f->ins.n, *to = xalloc(NULL, nv * sizeof *to);
  memset(to, 0, nv * sizeof *to);
  for (u32 b = 0; b < f->blk.n; b++) for (u32 j = 0; j < f->blk.p[b].ins.n; j++)
    for (u32 n = uses(f, f->blk.p[b].ins.p[j]), q = 0; q < n; q++) {
      u32 v = *Use[q];
      if (v >= nv || f->ins.p[v].op != OP_CONST) continue;
      if (!to[v]) {
        Ins c = f->ins.p[v];
        to[v] = word(g, c.ty, c.imm, c.hi), uses(f, f->blk.p[b].ins.p[j]);
      }
      *Use[q] = to[v];
    }
  for (u32 b = 0; b < f->blk.n; b++) {
    VecU *l = &f->blk.p[b].ins;
    u32 n = 0;
    for (u32 j = 0; j < l->n; j++) if (f->ins.p[l->p[j]].op != OP_CONST) l->p[n++] = l->p[j];
    l->n = n;
  }
  free(to);
}

enum { ALWAYS = NONE };
typedef struct { Nest *g; Fn *f; Loops ls; u32 *loop, *pred, *enter, scratch; Ring **ring; VecU order; bool *dom, bad; } Flat;

static u32 add(Fn *f, Line *l, Ins i) {
  u32 v = ir_new(f, i);
  vpush(*l, ((Item){v, NULL}));
  return v;
}

static u32 add2(Fn *f, Line *l, u8 op, u8 ty, u32 a, u32 b) { return add(f, l, (Ins){.op = op, .ty = ty, .a = a, .b = b}); }

static u32 choose(Flat *s, Line *l, u32 p, u32 a, u32 b) {
  if (p == ALWAYS || a == b) return a;
  return add(s->f, l, (Ins){.op = OP_SELECT, .ty = s->f->ins.p[a].ty, .ct = s->f->ins.p[a].ct, .a = p, .b = a, .c = b});
}

static u32 both(Flat *s, Line *l, u32 p, u32 q) { return p == ALWAYS ? q : q == ALWAYS ? p : add2(s->f, l, OP_AND, T_I32, p, q); }

static bool within(const Flat *s, u32 b, u32 r) {
  if (r == NONE) return true;
  for (u32 k = s->loop[b]; k != NONE; k = s->ls.p[k].parent) if (k == r) return true;
  return false;
}

static u32 inner_loop(const Flat *s, u32 b, u32 r) {
  u32 at = NONE;
  for (u32 k = s->loop[b]; k != r && k != NONE; k = s->ls.p[k].parent) at = k;
  return at;
}

static u32 test(Flat *s, Line *l, u32 v) {
  const Ins *i = s->f->ins.p + v;
  if ((i->op >= OP_EQ && i->op <= OP_SLE) || (i->op >= OP_FEQ && i->op <= OP_FLE)) return v;
  return add2(s->f, l, OP_NE, T_I32, v, word(s->g, i->ty, 0, 0));
}

static u32 exit_code(const Flat *s, u32 r, u32 from, u32 to, u32 *count) {
  const Loop *c = s->ls.p + r;
  const u32 *t;
  u32 n = 0, at = 0;
  for (u32 k = 0; k < c->blk.n; k++) for (u32 e = ir_succ(s->f, c->blk.p[k], &t), j = 0; j < e; j++) if (!within(s, t[j], r)) {
    bool again = false;
    for (u32 q = 0; q < j; q++) again |= t[q] == t[j];
    if (again) continue;
    if (c->blk.p[k] == from && t[j] == to) at = n;
    n++;
  }
  if (count) *count = n;
  u32 top = s->f->blk.n - s->g->exit.n;
  return to != NONE && to >= top ? s->g->exit.p[to - top].code : 0x9e3779b9u * (at + 1) ^ (r << 7 | 1);
}

static u32 edge(Flat *s, Line *l, u32 r, u32 a, u32 b) {
  Fn *f = s->f;
  u32 c = inner_loop(s, a, r), n;
  if (c != NONE) {
    u64 code = exit_code(s, c, a, b, &n);
    return n == 1 ? s->enter[c] : add2(f, l, OP_EQ, T_I32, s->ring[c]->code, word(s->g, T_I32, code, 0));
  }
  Ins t = f->ins.p[f->blk.p[a].ins.p[f->blk.p[a].ins.n - 1]];
  u32 p = s->pred[a];
  if (t.op == OP_JMP) return p;
  if (t.op == OP_BR) {
    if (t.t[0] == t.t[1]) return p;
    u32 q = test(s, l, t.a);
    return both(s, l, p, t.t[0] == b ? q : add2(f, l, OP_XOR, T_I32, q, word(s->g, T_I32, 1, 0)));
  }
  u32 hit = 0, other = 0;
  bool any = t.t[0] == b;
  for (u32 k = 0; k < t.nlist; k += 2) {
    u32 to = f->pool.p[t.list + k + 1], q = add2(f, l, OP_EQ, T_I32, t.a, word(s->g, f->ins.p[t.a].ty, f->cases.p[f->pool.p[t.list + k]], 0));
    u32 *at = to == b ? &hit : &other;
    *at = *at ? add2(f, l, OP_OR, T_I32, *at, q) : q;
  }
  if (any) hit = other ? add2(f, l, OP_XOR, T_I32, other, word(s->g, T_I32, 1, 0)) : 0;
  return hit ? both(s, l, p, hit) : p;
}

static bool certain(const Flat *s, u32 r, u32 from, u32 to) {
  u32 nb = s->f->blk.n;
  bool *seen = xalloc(NULL, nb), ok = true;
  VecU work = {0};
  memset(seen, 0, nb), vpush(work, from), seen[from] = true;
  while (work.n && ok) {
    u32 b = work.p[--work.n], c = inner_loop(s, b, r), one[1] = {b};
    const u32 *from_ = c == NONE ? one : s->ls.p[c].blk.p, *t;
    for (u32 k = 0, m = c == NONE ? 1 : s->ls.p[c].blk.n; k < m; k++) for (u32 n = ir_succ(s->f, from_[k], &t), j = 0; j < n; j++) {
      if (t[j] == to || (c != NONE && within(s, t[j], c))) continue;
      if (!within(s, t[j], r) || (r != NONE && t[j] == s->ls.p[r].head)) ok = false;
      else if (!seen[t[j]]) seen[t[j]] = true, vpush(work, t[j]);
    }
  }
  free(seen), free(work.p);
  return ok;
}

static u32 merge(Flat *s, Line *l, u32 r, u32 b, const Ins *phi, bool back) {
  Fn *f = s->f;
  u32 v = 0;
  for (u32 k = 0; k < phi->nlist; k += 2) {
    u32 a = f->pool.p[phi->list + k], x = f->pool.p[phi->list + k + 1];
    u32 c = inner_loop(s, b, r);
    if (back != (back ? within(s, a, r) : c != NONE && within(s, a, c))) continue;
    if (!v) { v = x; continue; }
    if (x != v) v = choose(s, l, edge(s, l, r, a, b), x, v);
  }
  return v;
}

static void guard(Flat *s, Line *l, u32 v, u32 p) {
  Fn *f = s->f;
  Ins i = f->ins.p[v];
  switch (i.op) {
  case OP_LOAD: case OP_STORE:
    s->bad |= (i.flags & IF_VOLATILE) || ty_size(M, f->ins.p + (i.op == OP_LOAD ? v : i.b)) > 64;
    i.a = choose(s, l, p, i.a, s->scratch);
    break;
  case OP_UDIV: case OP_SDIV: case OP_UREM: case OP_SREM:
    if (f->ins.p[i.b].op != OP_PARAM) i.b = choose(s, l, p, i.b, word(s->g, i.ty, 1, 0));
    break;
  case OP_F2S: case OP_F2U: i.a = choose(s, l, p, i.a, word(s->g, f->ins.p[i.a].ty, 0, 0)); break;
  case OP_NATIVE: {
    LaneUse u = lane_use(f, &i);
    if (i.flags & IF_PURE) break;
    if (u.kind == LANE_OTHER || u.kind == LANE_PURE || u.bytes > 64) { s->bad = true; break; }
    VecU list = {0};
    for (u32 k = 0; k < i.nlist; k++) vpush(list, f->pool.p[i.list + k]);
    list.p[u.address] = choose(s, l, p, list.p[u.address], s->scratch);
    i.list = ir_list(f, list.p, list.n), free(list.p);
    break;
  }
  case OP_MCOPY: case OP_MSET: case OP_CALL: case OP_ICALL: s->bad = true; break;
  default: break;
  }
  f->ins.p[v] = i, vpush(*l, ((Item){v, NULL}));
}

static void flatten(Flat *s, u32 r, Line *l) {
  Fn *f = s->f;
  u32 head = r == NONE ? 0 : s->ls.p[r].head, top = f->blk.n - s->g->exit.n;
  for (u32 q = 0; q < s->order.n; q++) {
    u32 b = s->order.p[q], c = inner_loop(s, b, r), p = 0;
    if (b >= top || !within(s, b, r) || (c != NONE && s->ls.p[c].head != b)) continue;
    if (b == head) p = ALWAYS;
    else {
      u32 d = head;
      for (u32 j = 0; j < q; j++) {
        u32 x = s->order.p[j], y = inner_loop(s, x, r);
        if (within(s, x, r) && (y == NONE || s->ls.p[y].head == x) && s->dom[(size_t)b * f->blk.n + x]) d = x;
      }
      if (certain(s, r, d, b)) p = inner_loop(s, d, r) == NONE ? s->pred[d] : s->enter[inner_loop(s, d, r)];
      else for (u32 k = 0; k < f->blk.p[b].pred.n; k++) {
        u32 a = f->blk.p[b].pred.p[k];
        if (c != NONE && within(s, a, c)) continue;
        u32 e = edge(s, l, r, a, b);
        p = !p ? e : p == ALWAYS || e == ALWAYS ? ALWAYS : add2(f, l, OP_OR, T_I32, p, e);
      }
    }
    if (c == NONE) {
      s->pred[b] = p;
      for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
        u32 v = f->blk.p[b].ins.p[k];
        Ins i = f->ins.p[v];
        if (op_is_term(i.op)) break;
        if (i.op == OP_CONST || i.op == OP_PARAM || i.op == OP_NOP) continue;
        if (i.op == OP_PHI) {
          if (b == head) continue;
          u32 x = merge(s, l, r, b, &i, false);
          f->ins.p[v] = (Ins){.op = OP_COPY, .ty = i.ty, .ct = i.ct, .a = x}, vpush(*l, ((Item){v, NULL}));
        } else if (p == ALWAYS) vpush(*l, ((Item){v, NULL}));
        else guard(s, l, v, p);
      }
      continue;
    }
    Ring *x = xalloc(NULL, sizeof *x);
    u32 exits, code = 0;
    memset(x, 0, sizeof *x), s->ring[c] = x, s->enter[c] = p, x->go = p == ALWAYS ? 0 : p;
    exit_code(s, c, NONE, NONE, &exits);
    if (!exits) s->bad = true;
    for (u32 k = 0; k < f->blk.p[b].ins.n && f->ins.p[f->blk.p[b].ins.p[k]].op == OP_PHI; k++) {
      Ins i = f->ins.p[f->blk.p[b].ins.p[k]];
      vpush(x->phi, f->blk.p[b].ins.p[k]);
      u32 v = merge(s, l, r, b, &i, false);
      vpush(x->first, v);
    }
    flatten(s, c, &x->body);
    for (u32 k = 0; k < x->phi.n; k++) { Ins i = f->ins.p[x->phi.p[k]]; u32 v = merge(s, &x->body, c, b, &i, true); vpush(x->next, v); }
    for (u32 k = 0; k < f->blk.p[b].pred.n; k++) if (within(s, f->blk.p[b].pred.p[k], c)) {
      u32 e = edge(s, &x->body, c, f->blk.p[b].pred.p[k], b);
      x->again = !x->again ? e : e == ALWAYS || x->again == ALWAYS ? ALWAYS : add2(f, &x->body, OP_OR, T_I32, x->again, e);
    }
    if (x->again == ALWAYS) x->again = 0, s->bad = true;
    for (u32 k = 0; k < s->ls.p[c].blk.n && exits > 1; k++) {
      u32 a = s->ls.p[c].blk.p[k];
      const u32 *t;
      VecU to = {0};
      for (u32 n = ir_succ(f, a, &t), j = 0; j < n; j++) if (!within(s, t[j], c)) {
        bool again = false;
        for (u32 z = 0; z < to.n; z++) again |= to.p[z] == t[j];
        if (!again) vpush(to, t[j]);
      }
      for (u32 j = 0; j < to.n; j++) {
        u32 y = word(s->g, T_I32, exit_code(s, c, a, to.p[j], NULL), 0);
        code = code ? choose(s, &x->body, edge(s, &x->body, c, a, to.p[j]), y, code) : y;
      }
      free(to.p);
    }
    if (code) x->code = add(f, &x->body, (Ins){.op = OP_COPY, .ty = T_I32, .a = code});
    vpush(*l, ((Item){0, x}));
  }
}

static void walk(const Flat *s, u32 b, bool *seen, VecU *post) {
  VecU to = {0};
  const u32 *t;
  for (u32 n = ir_succ(s->f, b, &t), k = 0; k < n; k++) vpush(to, t[k]);
  seen[b] = true;
  for (u32 k = 0; k < to.n; k++) if (!seen[to.p[k]]) walk(s, to.p[k], seen, post);
  vpush(*post, b), free(to.p);
}

static void need(bool *live, u32 v, bool *more) {
  if (v && !live[v]) live[v] = *more = true;
}

static void mark(Nest *g, const Line *l, bool *live, bool *more) {
  for (u32 k = l->n; k-- > 0;) {
    const Ring *x = l->p[k].ring;
    u32 v = l->p[k].v;
    if (x) {
      need(live, x->go, more), need(live, x->again, more);
      for (u32 j = 0; j < x->phi.n; j++) if (live[x->phi.p[j]]) need(live, x->first.p[j], more), need(live, x->next.p[j], more);
      mark(g, &x->body, live, more);
    } else if (live[v] || op_has_effect(g->f.ins.p + v)) for (u32 n = uses(&g->f, v), q = 0; q < n; q++) need(live, *Use[q], more);
  }
}

static void sweep(Nest *g, Line *l, const bool *live) {
  u32 n = 0;
  for (u32 k = 0; k < l->n; k++) {
    Ring *x = l->p[k].ring;
    if (x) {
      u32 m = 0;
      for (u32 j = 0; j < x->phi.n; j++) if (live[x->phi.p[j]]) x->phi.p[m] = x->phi.p[j], x->first.p[m] = x->first.p[j], x->next.p[m] = x->next.p[j], m++;
      x->phi.n = x->first.n = x->next.n = m;
      sweep(g, &x->body, live);
    } else if (!live[l->p[k].v] && !op_has_effect(g->f.ins.p + l->p[k].v)) continue;
    l->p[n++] = l->p[k];
  }
  l->n = n;
}

static u32 cost(const Fn *f, const Line *l) {
  u32 n = 1;
  for (u32 k = 0; k < l->n; k++) n += l->p[k].ring ? 4 * cost(f, &l->p[k].ring->body) : f->ins.p[l->p[k].v].op != OP_COPY;
  return n;
}

static void count(Fn *f, const Line *l, u32 *n) {
  for (u32 k = 0; k < l->n; k++) {
    const Ring *x = l->p[k].ring;
    if (!x) { for (u32 u = uses(f, l->p[k].v), q = 0; q < u; q++) n[*Use[q]]++; continue; }
    n[x->go]++, n[x->again]++;
    for (u32 j = 0; j < x->phi.n; j++) n[x->first.p[j]]++, n[x->next.p[j]]++;
    count(f, &x->body, n);
  }
}

static void defined(const Line *l, VecU *out) {
  for (u32 k = 0; k < l->n; k++) {
    const Ring *x = l->p[k].ring;
    if (!x) { vpush(*out, l->p[k].v); continue; }
    for (u32 j = 0; j < x->phi.n; j++) vpush(*out, x->phi.p[j]);
    defined(&x->body, out);
  }
}

typedef struct { Nest *g; Vec(Block) blk; u32 *all, *sub, n; } Raise;

static u32 now(const Raise *r, u32 v) { return v < r->n && r->sub[v] ? r->sub[v] : v; }

static u32 opened(Raise *r) {
  vpush(r->blk, ((Block){.loop = NONE}));
  return r->blk.n - 1;
}

static u32 blank(Raise *r, u32 at, const Ins *i) {
  if (i->ty != T_NAT) return word(r->g, i->ty, 0, 0);
  return put(&r->g->f, &r->blk.p[at].ins, (Ins){.op = OP_NATIVE, .ty = T_NAT, .ct = i->ct, .flags = IF_PURE, .text = xfmt("(%s){0}", M->ct.p[i->ct].name)});
}

static u32 raise_line(Raise *r, u32 at, const Line *l) {
  Fn *f = &r->g->f;
  for (u32 k = 0; k < l->n; k++) {
    const Ring *x = l->p[k].ring;
    if (!x) {
      u32 v = l->p[k].v;
      for (u32 n = uses(f, v), q = 0; q < n; q++) *Use[q] = now(r, *Use[q]);
      vpush(r->blk.p[at].ins, v);
      continue;
    }
    VecU first = {0}, def = {0}, zero = {0};
    u32 go = now(r, x->go), head = opened(r), *in = xalloc(NULL, r->n * sizeof *in);
    memset(in, 0, r->n * sizeof *in);
    Line own = {0};
    vpush(own, l->p[k]), count(f, &own, in), in[x->go]--;
    for (u32 j = 0; j < x->phi.n; j++) in[x->first.p[j]]--, vpush(first, now(r, x->first.p[j]));
    if (go) {
      defined(&own, &def);
      for (u32 j = 0; j < def.n; j++) { u32 z = r->all[def.p[j]] > in[def.p[j]] ? blank(r, at, f->ins.p + def.p[j]) : 0; vpush(zero, z); }
    }
    free(own.p), free(in);
    for (u32 j = 0; j < x->phi.n; j++) vpush(r->blk.p[head].ins, x->phi.p[j]);
    u32 tail = raise_line(r, head, &x->body), next = opened(r);
    for (u32 j = 0; j < x->phi.n; j++) {
      u32 list[4] = {at, first.p[j], tail, now(r, x->next.p[j])}, p = ir_list(f, list, 4);
      f->ins.p[x->phi.p[j]].list = p, f->ins.p[x->phi.p[j]].nlist = 4;
    }
    put(f, &r->blk.p[at].ins, go ? (Ins){.op = OP_BR, .a = go, .t = {head, next}, .flags = IF_LIKELY} : (Ins){.op = OP_JMP, .t = {head}});
    put(f, &r->blk.p[tail].ins, (Ins){.op = OP_BR, .a = now(r, x->again), .t = {head, next}, .flags = IF_LIKELY});
    for (u32 j = 0; j < zero.n; j++) if (zero.p[j]) {
      u32 v = def.p[j], list[4] = {at, zero.p[j], tail, now(r, v)}, p = ir_list(f, list, 4);
      r->sub[v] = put(f, &r->blk.p[next].ins, (Ins){.op = OP_PHI, .ty = f->ins.p[v].ty, .ct = f->ins.p[v].ct, .list = p, .nlist = 4});
    }
    free(first.p), free(def.p), free(zero.p);
    at = next;
  }
  return at;
}

static void spread(Line *l, const VecU *v) { for (u32 k = 0; k < v->n; k++) vpush(*l, ((Item){v->p[k], NULL})); }

static void rings_free(Line *l) {
  for (u32 k = 0; k < l->n; k++) {
    Ring *x = l->p[k].ring;
    if (x) rings_free(&x->body), free(x->phi.p), free(x->first.p), free(x->next.p), free(x);
  }
  free(l->p), *l = (Line){0};
}

static bool raise_nest(Nest *g) {
  Fn *f = &g->f;
  Ring *x = NULL;
  for (u32 k = 0; k < g->line.n; k++) if (g->line.p[k].ring) x = g->line.p[k].ring;
  if (!x || x->go || x->phi.n != g->state.n) return false;
  u32 share = 8192 / cost(f, &x->body) + 2;
  g->budget = share + rng_below(&R, share);
  u32 left = ir_new(f, (Ins){.op = OP_PHI, .ty = T_I32});
  u32 less = add2(f, &x->body, OP_ADD, T_I32, left, word(g, T_I32, 0xffffffff, 0)), more = x->again;
  x->again = add2(f, &x->body, OP_AND, T_I32, more, add2(f, &x->body, OP_NE, T_I32, less, word(g, T_I32, 0, 0)));
  VecU l = {0};
  for (u32 k = 0; k < g->state.n; k++) cell_store(f, &l, 1, g->state.p + k, x->next.p[k]);
  for (u32 k = 0; k < g->out.n; k++) cell_store(f, &l, 1, g->out.p + k, g->value.p[k]);
  u32 code = x->code ? x->code : word(g, T_I32, g->exit.p[0].code, 0);
  u32 r = put(f, &l, (Ins){.op = OP_SELECT, .ty = T_I32, .a = more, .b = word(g, T_I32, g->again, 0), .c = code});
  put(f, &l, (Ins){.op = OP_RET, .a = r});
  vpush(x->phi, left), vpush(x->first, word(g, T_I32, g->budget, 0)), vpush(x->next, less);
  spread(&g->line, &l), free(l.p);
  bool *live = xalloc(NULL, f->ins.n), again = true;
  memset(live, 0, f->ins.n);
  while (again) again = false, mark(g, &g->line, live, &again);
  sweep(g, &g->line, live), free(live);
  Raise y = {.g = g, .n = f->ins.n};
  y.all = xalloc(NULL, y.n * sizeof(u32)), y.sub = xalloc(NULL, y.n * sizeof(u32));
  memset(y.all, 0, y.n * sizeof(u32)), memset(y.sub, 0, y.n * sizeof(u32));
  count(f, &g->line, y.all), raise_line(&y, opened(&y), &g->line);
  for (u32 b = 0; b < f->blk.n; b++) free(f->blk.p[b].ins.p), free(f->blk.p[b].pred.p);
  free(f->blk.p), f->blk.p = y.blk.p, f->blk.n = y.blk.n, f->blk.cap = y.blk.cap;
  free(y.all), free(y.sub), rings_free(&g->line);
  return true;
}

static bool shape(Nest *g) {
  Fn *f = &g->f;
  Flat s = {.g = g, .f = f};
  opt_loops(M, f, &s.ls), ir_preds(f);
  u32 nb = f->blk.n;
  s.loop = xalloc(NULL, nb * sizeof(u32)), s.pred = xalloc(NULL, nb * sizeof(u32));
  s.enter = xalloc(NULL, (s.ls.n + 1) * sizeof(u32)), s.ring = xalloc(NULL, (s.ls.n + 1) * sizeof(Ring *)), s.dom = dominators(f);
  memset(s.loop, 255, nb * sizeof(u32)), memset(s.pred, 0, nb * sizeof(u32));
  for (u32 k = 0; k < s.ls.n; k++) for (u32 j = 0; j < s.ls.p[k].blk.n; j++) {
    u32 *at = s.loop + s.ls.p[k].blk.p[j];
    if (*at == NONE || s.ls.p[*at].depth < s.ls.p[k].depth) *at = k;
  }
  VecU post = {0};
  bool *seen = xalloc(NULL, nb);
  memset(seen, 0, nb), walk(&s, 0, seen, &post);
  for (u32 k = post.n; k-- > 0;) vpush(s.order, post.p[k]);
  for (u32 k = 0; k < nb; k++) for (u32 j = 0; j < f->blk.p[k].pred.n; j++)
    if (seen[k]) for (u32 x = 0, y = 0; x < s.order.n; x++) {
      y |= s.order.p[x] == f->blk.p[k].pred.p[j];
      if (s.order.p[x] == k) { s.bad |= !y && !s.dom[(size_t)f->blk.p[k].pred.p[j] * nb + k]; break; }
    }
  s.scratch = add2(f, &g->line, OP_PADD, T_PTR, 1, word(g, T_I64, g->scratch, 0));
  if (!s.bad) flatten(&s, NONE, &g->line);
  free(seen), free(post.p), free(s.order.p), free(s.loop), free(s.pred), free(s.enter), free(s.ring), free(s.dom);
  for (u32 k = 0; k < s.ls.n; k++) free(s.ls.p[k].blk.p);
  free(s.ls.p);
  return !s.bad;
}

typedef struct { Fn *f; Nest *g; VecU out; bool lanes; } Weave;

static u32 w_word(Weave *w, u8 ty, u64 v) { return word(w->g, ty, v, 0); }

static bool is_word(const Fn *f, u32 v) { return f->ins.p[v].op == OP_PARAM; }

static void divide(Weave *w, u32 v, u64 d) {
  Fn *f = w->f;
  VecU *l = &w->out;
  Ins i = f->ins.p[v];
  u8 ty = i.ty, wide = ty == T_I64 ? T_I128 : T_I64;
  u32 n = ty == T_I64 ? 64 : 32, s = 0;
  while (((u128)1 << s) < d) s++;
  u64 magic = (u64)(((((u128)1 << s) - d) << n) / d + 1);
  u32 p = two(f, l, OP_MUL, wide, one(f, l, OP_ZEXT, wide, i.a), one(f, l, OP_ZEXT, wide, w_word(w, ty, magic)));
  u32 hi = one(f, l, OP_TRUNC, ty, two(f, l, OP_LSHR, wide, p, w_word(w, wide, n)));
  u32 half = two(f, l, OP_LSHR, ty, two(f, l, OP_SUB, ty, i.a, hi), w_word(w, ty, 1));
  Ins q = {.op = OP_LSHR, .ty = ty, .a = two(f, l, OP_ADD, ty, hi, half), .b = w_word(w, ty, s - 1)};
  if (i.op == OP_UREM) {
    u32 k = put(f, l, q);
    q = (Ins){.op = OP_ADD, .ty = ty, .a = i.a, .b = two(f, l, OP_MUL, ty, k, w_word(w, ty, 0 - d))};
  }
  f->ins.p[v] = q, vpush(*l, v);
}

static bool blend(Weave *w, u32 v) {
  Fn *f = w->f;
  VecU *l = &w->out;
  Ins i = f->ins.p[v];
  u8 ty = i.ty;
  if (ty < T_I8 || ty > T_I64) return false;
  switch (i.op) {
  case OP_UDIV: case OP_UREM: {
    if (ty < T_I32 || !is_word(f, i.b)) return false;
    u64 d = 0;
    for (u32 k = 0; k < w->g->word.n; k++) if (w->g->word.p[k].value == i.b) d = w->g->word.p[k].lo;
    if (ty == T_I32) d = (u32)d;
    if (d < 2) return false;
    divide(w, v, d);
    return true;
  }
  case OP_ADD: case OP_SUB: {
    if (is_word(f, i.a) || is_word(f, i.b)) return false;
    bool less = i.op == OP_SUB;
    if (w->lanes && ty <= T_I32) i.b = two(f, l, OP_MUL, ty, i.b, w_word(w, ty, less ? ~0ull : 1));
    else {
      i.b = two(f, l, OP_XOR, ty, i.b, w_word(w, ty, less ? ~0ull : 0));
      i.a = two(f, l, OP_ADD, ty, i.a, w_word(w, ty, less));
    }
    i.op = OP_ADD, f->ins.p[v] = i, vpush(*l, v);
    return true;
  }
  case OP_NEG: case OP_NOT:
    i.a = two(f, l, OP_XOR, ty, i.a, w_word(w, ty, ~0ull)), i.b = w_word(w, ty, i.op == OP_NEG), i.op = OP_ADD;
    f->ins.p[v] = i, vpush(*l, v);
    return true;
  case OP_AND: case OP_OR: case OP_XOR: {
    if (is_word(f, i.a)) { u32 t = i.a; i.a = i.b, i.b = t; }
    if (is_word(f, i.a)) return false;
    if (is_word(f, i.b)) {
      u64 c = 0;
      for (u32 k = 0; k < w->g->word.n; k++) if (w->g->word.p[k].value == i.b) c = w->g->word.p[k].lo;
      u64 keep = i.op == OP_AND ? c : i.op == OP_OR ? ~c : ~0ull, flip = i.op == OP_AND ? 0 : c;
      i.a = two(f, l, OP_AND, ty, i.a, w_word(w, ty, keep)), i.b = w_word(w, ty, flip);
    } else {
      u32 both = two(f, l, OP_AND, ty, two(f, l, OP_AND, ty, i.a, i.b), w_word(w, ty, i.op == OP_XOR ? 0 : ~0ull));
      u32 odd = two(f, l, OP_AND, ty, two(f, l, OP_XOR, ty, i.a, i.b), w_word(w, ty, i.op == OP_AND ? 0 : ~0ull));
      i.a = both, i.b = odd;
    }
    i.op = OP_XOR, f->ins.p[v] = i, vpush(*l, v);
    return true;
  }
  default: return false;
  }
}

static void weave(Nest *g) {
  Fn *f = &g->f;
  Loops ls = {0};
  opt_loops(M, f, &ls);
  for (u32 b = 0; b < f->blk.n; b++) {
    VecU *l = &f->blk.p[b].ins;
    Weave w = {.f = f, .g = g, .lanes = f->blk.p[b].loop == b};
    for (u32 j = 0; j < l->n; j++) w.lanes &= f->ins.p[l->p[j]].ty != T_NAT;
    for (u32 j = 0, n = l->n; j < n; j++) if (!blend(&w, l->p[j])) vpush(w.out, l->p[j]);
    free(l->p), *l = w.out;
  }
  for (u32 k = 0; k < ls.n; k++) free(ls.p[k].blk.p);
  free(ls.p);
}

typedef struct { const Nest *g; u32 *index, n; } Naming;

static const char *pooled(u32 k) {
  while (Names.n <= k) vpush(Names, hard_ident(M));
  return Names.p[k];
}

static const char *name_of(void *ctx, u32 v) {
  Naming *c = ctx;
  if (!c->index[v]) c->index[v] = ++c->n;
  return pooled(c->index[v]);
}

static void leave(void *ctx, u32 from, u32 to, Buf *o) {
  const Fn *f = &((Naming *)ctx)->g->f;
  const VecU *l = &f->blk.p[from].ins;
  (void)to, bprintf(o, "return %s; ", name_of(ctx, f->ins.p[l->p[l->n - 1]].a));
}

static u32 body(Nest *g, Buf *o) {
  Fn *f = &g->f;
  Naming c = {g, xalloc(NULL, f->ins.n * sizeof(u32)), 2};
  u32 *blk = xalloc(NULL, f->blk.n * sizeof *blk);
  memset(c.index, 0, f->ins.n * sizeof *c.index), name_of(&c, 1);
  for (u32 b = 0; b < f->blk.n; b++) blk[b] = b;
  for (u32 k = 0; k < g->word.n; k++) name_of(&c, g->word.p[k].value);
  irc_region(M, f, blk, f->blk.n, &(Irc){name_of, &c, &R, 0}, leave, o);
  free(c.index), free(blk);
  return c.n;
}

static bool letter(char c) { return c == '_' || (c >= '0' && c <= '9') || ((c | 32) >= 'a' && (c | 32) <= 'z'); }

static void settle(const Buf *a, const Buf *b, u32 used, Buf *o) {
  Vec(char *) seen = {0};
  for (u32 i = 0, j = 0; i < a->n;) {
    if (!letter(a->p[i])) { vpush(*o, a->p[i]), i++, j++; continue; }
    u32 n = 0, k = 0, q = 0;
    while (i + n < a->n && letter(a->p[i + n])) n++;
    while (j + k < b->n && letter(b->p[j + k])) k++;
    if (n == k && !memcmp(a->p + i, b->p + j, n)) bput(o, a->p + i, n);
    else {
      char *s = xfmt("%.*s", (int)n, a->p + i);
      while (q < seen.n && strcmp(seen.p[q], s)) q++;
      if (q == seen.n) vpush(seen, s);
      else free(s);
      bputs(o, pooled(used + 1 + q));
    }
    i += n, j += k;
  }
  vpush(*o, 0), o->n--;
  for (u32 q = 0; q < seen.n; q++) free(seen.p[q]);
  free(seen.p);
}

static u32 width(const Word *w) { return w->ty == T_I128 ? 2 : 1; }

static Handler *handler(Nest *g) {
  Buf a = {0}, b = {0}, s = {0};
  u32 used = body(g, &a), n = 1;
  body(g, &b);
  for (u32 k = 0; k < g->word.n; k++) irc_type(M, g->f.ins.p + g->word.p[k].value, &s), bputs(&s, ","), n += width(g->word.p + k);
  bputs(&s, "\n"), settle(&a, &b, used, &s);
  free(a.p), free(b.p);
  for (u32 k = 0; k < Known.n; k++) if (!strcmp(Known.p[k].shape, s.p)) { free(s.p); return Known.p + k; }
  Handler h = {hard_ident(M), s.p, xalloc(NULL, n * sizeof(u32)), xalloc(NULL, n * sizeof(u64)), rng(&R) | 1};
  for (u32 k = 0; k < n; k++) h.at[k] = k, h.odd[k] = k + 1 < n ? rng(&R) | 1 : 1;
  for (u32 k = n; k > 1; k--) { u32 j = rng_below(&R, k), t = h.at[j]; h.at[j] = h.at[k - 1], h.at[k - 1] = t; }
  const char *io = pooled(3), *code = hard_ident(M), *key = hard_ident(M), *w = hard_ident(M), *sum = hard_ident(M), *x = hard_ident(M);
  Buf *o = &M->tail;
  bprintf(&M->head, "static %s unsigned %s(char *, char *, unsigned long) %s;\n", guard_code(M), h.name, hard_label(M, h.name));
  bprintf(o, "static unsigned %s(char *%s, char *%s, unsigned long %s) {\n  const volatile unsigned long *%s = (const volatile unsigned long *)%s;\n"
    "  unsigned long %s = 0, %s;\n", h.name, io, code, key, w, code, sum, x);
  for (u32 k = 0, q = 0; k < g->word.n; k++) {
    const Word *t = g->word.p + k;
    const char *v = pooled(4 + k);
    irc_type(M, g->f.ins.p + t->value, o), bprintf(o, " %s;\n", v);
    for (u32 z = 0; z < width(t); z++, q++) {
      bprintf(o, "  %s = %s[%u] ^ %s(%s + %#llxul), %s += %s * %#llxul;\n", x, w, h.at[q], Mix, key, (unsigned long long)(h.at[q] * h.step), sum, x, (unsigned long long)h.odd[q]);
      if (t->ty == T_F32) bprintf(o, "  %s = ((union { unsigned a; float b; }){(unsigned)%s}).b;\n", v, x);
      else if (t->ty == T_F64) bprintf(o, "  %s = ((union { unsigned long a; double b; }){%s}).b;\n", v, x);
      else if (z) bprintf(o, "  %s |= (unsigned __int128)%s << 64;\n", v, x);
      else bprintf(o, "  %s = (", v), irc_type(M, g->f.ins.p + t->value, o), bprintf(o, ")%s;\n", x);
    }
  }
  bprintf(o, "  if (__builtin_expect(%s + (%s[%u] ^ %s(%s + %#llxul)) != 0, 0)) %s();\n", sum, w, h.at[n - 1], Mix, key,
          (unsigned long long)(h.at[n - 1] * h.step), guard_stop(M));
  bputs(o, strchr(s.p, '\n') + 1), bputs(o, "}\n");
  vpush(Known, h);
  return Known.p + Known.n - 1;
}

static void install(Fn *f, Nest *g, u32 io) {
  const Handler *h = handler(g);
  const char *code = hard_ident(M);
  u32 n = 1, q = 0;
  u64 key = rng(&R), sum = 0;
  for (u32 k = 0; k < g->word.n; k++) n += width(g->word.p + k);
  u64 *w = xalloc(NULL, n * sizeof *w);
  for (u32 k = 0; k < g->word.n; k++) for (u32 z = 0; z < width(g->word.p + k); z++, q++) {
    const Word *t = g->word.p + k;
    u64 x = z ? t->hi : t->lo;
    if (t->ty == T_I8 || t->ty == T_I16 || t->ty == T_I32 || t->ty == T_F32) {
      u32 b = t->ty == T_I8 ? 8 : t->ty == T_I16 ? 16 : 32;
      x = (x & ((1ull << b) - 1)) | rng(&R) << b;
    }
    w[h->at[q]] = x ^ mix(key + h->at[q] * h->step), sum += x * h->odd[q];
  }
  w[h->at[q]] = (0 - sum) ^ mix(key + h->at[q] * h->step);
  bprintf(&M->head, "static const unsigned long %s[%u] %s %s = {", code, n, hard_label(M, code), guard_data(M));
  for (u32 k = 0; k < n; k++) bprintf(&M->head, "%#llxul%s", (unsigned long long)w[k], k + 1 < n ? "," : "};\n");
  vpush(M->sym, ((Sym){.kind = SYM_FUNC, .name = h->name, .sig = Call, .fn = NONE, .flags = SYM_PRIVATE}));
  vpush(M->sym, ((Sym){.kind = SYM_DATA, .name = code, .fn = NONE, .size = n * 8, .align = 8, .flags = SYM_PRIVATE | SYM_CONST}));
  VecU l = {0}, *old = &f->blk.p[g->block].ins;
  for (u32 k = 0; k < g->at; k++) vpush(l, old->p[k]);
  u32 arg[3] = {io};
  arg[1] = put(f, &l, (Ins){.op = OP_ADDR, .ty = T_PTR, .sym = M->sym.n - 1}), arg[2] = num(f, &l, T_I64, key);
  u32 r = put(f, &l, (Ins){.op = OP_CALL, .ty = T_I32, .sym = M->sym.n - 2, .sig = Call, .list = ir_list(f, arg, 3), .nlist = 3});
  for (u32 k = g->at; k < old->n; k++) vpush(l, old->p[k]);
  if (g->flat) {
    u32 t = l.p[--l.n], c = two(f, &l, OP_EQ, T_I32, r, num(f, &l, T_I32, g->again));
    f->ins.p[t].a = c, vpush(l, t);
    old = &f->blk.p[f->ins.p[t].t[1]].ins, t = old->p[old->n - 1];
    if (f->ins.p[t].op == OP_SWITCH) f->ins.p[t].a = r;
  } else if (f->ins.p[l.p[l.n - 1]].op == OP_SWITCH) f->ins.p[l.p[l.n - 1]].a = r;
  old = &f->blk.p[g->block].ins;
  free(old->p), f->blk.p[g->block].ins = l, free(w);
}

static void nest_free(Nest *g) {
  Fn *f = &g->f;
  for (u32 b = 0; b < f->blk.n; b++) free(f->blk.p[b].ins.p), free(f->blk.p[b].pred.p);
  free(f->ins.p), free(f->blk.p), free(f->pool.p), free(f->cases.p), free(g->word.p), free(g->exit.p);
  free(g->state.p), free(g->out.p), free(g->value.p), rings_free(&g->line), free(g);
}

#define COPY_VEC(v) ((v).p = memcpy(xalloc(NULL, ((v).n + 1) * sizeof *(v).p), (v).p, (v).n * sizeof *(v).p), (v).cap = (v).n)

static Fn copy_of(const Fn *f) {
  Fn c = *f;
  COPY_VEC(c.ins), COPY_VEC(c.blk), COPY_VEC(c.pool);
  c.cases.p = memcpy(xalloc(NULL, (c.cases.n + 1) * sizeof(u64)), f->cases.n ? (const void *)f->cases.p : "", c.cases.n * sizeof(u64)), c.cases.cap = c.cases.n;
  for (u32 b = 0; b < c.blk.n; b++) {
    VecU *l = &c.blk.p[b].ins;
    COPY_VEC(*l), c.blk.p[b].pred = (VecU){0};
  }
  return c;
}

static void drop_copy(Fn *f) {
  for (u32 b = 0; b < f->blk.n; b++) free(f->blk.p[b].ins.p), free(f->blk.p[b].pred.p);
  free(f->ins.p), free(f->blk.p), free(f->pool.p), free(f->cases.p);
}

static void lift_addresses(Fn *f, const VecU *blocks) {
  VecU top = {0};
  for (u32 k = 0; k < blocks->n; k++) {
    VecU *l = &f->blk.p[blocks->p[k]].ins;
    u32 n = 0;
    for (u32 j = 0; j < l->n; j++) if (f->ins.p[l->p[j]].op == OP_ADDR) vpush(top, l->p[j]); else l->p[n++] = l->p[j];
    l->n = n;
  }
  VecU *e = &f->blk.p[0].ins;
  for (u32 j = 0; top.n && j < e->n; j++) vpush(top, e->p[j]);
  if (top.n) free(e->p), *e = top;
}

static bool fits(const Fn *f, const Loop *l) {
  if (l->calls || !f->blk.p[l->head].hot) return false;
  for (u32 k = 0; k < l->blk.n; k++) if (l->blk.p[k] == 0) return false;
  return true;
}

static u64 weight(const Fn *f, const Loops *ls, u32 id) {
  const Loop *l = ls->p + id;
  u64 w = 0;
  for (u32 k = 0; k < l->blk.n; k++) if (f->blk.p[l->blk.p[k]].loop == l->head) w += f->blk.p[l->blk.p[k]].ins.n;
  for (u32 k = 0; k < ls->n; k++) if (ls->p[k].parent == id) w += weight(f, ls, k);
  return w * (l->trip ? l->trip : 4);
}

static bool leaves(const Fn *f, const Loop *l) {
  for (u32 k = 0; k < l->blk.n; k++) {
    const u32 *s;
    for (u32 n = ir_succ(f, l->blk.p[k], &s), j = 0; j < n; j++) {
      bool in = false;
      for (u32 q = 0; q < l->blk.n; q++) in |= l->blk.p[q] == s[j];
      if (!in) return true;
    }
  }
  return false;
}

u32 strip_nests(Module *m, Fn *f) {
  Loops ls = {0};
  Vec(Loop) pick = {0};
  start(m), opt_loops(m, f, &ls);
  for (u32 k = 0; k < ls.n; k++) {
    bool inner = true, seen = false;
    for (u32 j = 0; j < ls.n; j++) inner &= ls.p[j].parent != k;
    if (!inner || !fits(f, ls.p + k)) continue;
    u32 at = k;
    while (ls.p[at].parent != NONE && fits(f, ls.p + ls.p[at].parent) && weight(f, &ls, at) < 400) at = ls.p[at].parent;
    for (u32 j = 0; j < pick.n; j++) seen |= pick.p[j].head == ls.p[at].head;
    if (!seen && leaves(f, ls.p + at)) vpush(pick, ls.p[at]);
  }
  for (u32 k = 0; k < pick.n; k++) for (u32 j = 0; j < pick.n; j++) for (u32 q = 0; j != k && q < pick.p[k].blk.n; q++)
    if (pick.p[k].blk.p[q] == pick.p[j].head && pick.p[j].blk.n) pick.p[j].blk.n = 0;
  u32 size = 0, done = 0, io = 0;
  for (u32 k = 0; k < pick.n; k++) if (pick.p[k].blk.n) {
    if (!io) {
      VecU *l = &f->blk.p[0].ins;
      io = ir_new(f, (Ins){.op = OP_SLOT, .ty = T_PTR, .align = 16}), vpush(*l, io);
      memmove(l->p + 1, l->p, (l->n - 1) * sizeof *l->p), l->p[0] = io;
    }
    bool flat = f->level >= L_BALANCED;
    u32 was = size;
    lift_addresses(f, &pick.p[k].blk);
    Fn keep = flat ? copy_of(f) : (Fn){0};
    Nest *g = outline(f, &pick.p[k].blk, pick.p[k].head, io, flat, &size);
    if (flat && !(shape(g) && raise_nest(g))) { drop_copy(f), *f = keep, size = was, nest_free(g); continue; }
    if (flat) drop_copy(&keep);
    hide_numbers(g), weave(g), install(f, g, io), nest_free(g), done++;
  }
  if (io) f->ins.p[io].imm = MAX(size, 8), opt_clean(m, f);
  for (u32 k = 0; k < ls.n; k++) free(ls.p[k].blk.p);
  free(ls.p), free(pick.p);
  return done;
}
