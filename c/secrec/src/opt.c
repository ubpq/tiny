#include "vm.h"

typedef struct { u32 slot; i64 off; } Place;
typedef struct { u32 off, size, ct; u8 ty; bool mem; u32 slot; } Piece;
typedef Vec(Piece) Pieces;

static Module *M;
static Fn *F;
static u32 *Fwd, Nfwd, *Num, *Idom, *Home, *Tin, *Tout, Nblk;
static VecU Rpo, Fresh;
static bool Changed;

static u32 ty_bits(u8 ty) {
  static const u8 w[] = {0, 8, 16, 32, 64, 128, 32, 64, 64, 0};
  return w[ty];
}

static bool ty_int(u8 ty) { return (ty >= T_I8 && ty <= T_I128) || ty == T_PTR; }

static u128 ty_mask(u8 ty) { return ty_bits(ty) >= 128 ? ~(u128)0 : ((u128)1 << ty_bits(ty)) - 1; }

static u32 live(u32 v) {
  while (v < Nfwd && Fwd[v] != v) Fwd[v] = Fwd[Fwd[v]], v = Fwd[v];
  return v;
}

static void replace_with(u32 v, u32 by) {
  if ((by = live(by)) == v) return;
  Fwd[v] = by, F->ins.p[v].op = OP_NOP, F->ins.p[v].ty = T_VOID, Changed = true;
}

static void fwd_grow(void) {
  if (Nfwd >= F->ins.n) return;
  Fwd = xalloc(Fwd, F->ins.n * sizeof *Fwd), Home = xalloc(Home, F->ins.n * sizeof *Home);
  for (u32 i = Nfwd; i < F->ins.n; i++) Fwd[i] = i, Home[i] = NONE;
  Nfwd = F->ins.n;
}

static void fwd_reset(void) { Nfwd = 0, fwd_grow(); }

static void each_use(Ins *i, void (*fn)(u32 *)) {
  if (i->a) fn(&i->a);
  if (i->b) fn(&i->b);
  if (i->c) fn(&i->c);
  if (i->op == OP_SWITCH) return;
  u32 step = i->op == OP_PHI ? 2 : 1;
  for (u32 k = step - 1; k < i->nlist; k += step) fn(F->pool.p + i->list + k);
}

static void use_live(u32 *u) { *u = live(*u); }

static u32 **Use, Uses;

static u32 uses(Ins *i) {
  u32 n = ir_uses(F, i, Use, Uses);
  if (n <= Uses) return n;
  Uses = n + 64, Use = xalloc(Use, Uses * sizeof *Use);
  return ir_uses(F, i, Use, Uses);
}

static void commit(void) {
  fwd_grow();
  if (Fresh.n) {
    VecU *l = &F->blk.p[0].ins;
    vgrow(*l, Fresh.n);
    memmove(l->p + Fresh.n, l->p, l->n * sizeof *l->p);
    memcpy(l->p, Fresh.p, Fresh.n * sizeof *l->p);
    l->n += Fresh.n, Fresh.n = 0;
  }
  for (u32 b = 0; b < F->blk.n; b++) {
    VecU *l = &F->blk.p[b].ins;
    u32 n = 0;
    for (u32 k = 0; k < l->n; k++) {
      Ins *i = F->ins.p + l->p[k];
      if (i->op == OP_NOP) continue;
      each_use(i, use_live), l->p[n++] = l->p[k];
    }
    l->n = n;
  }
}

static u32 new_ins(Ins i, u32 home) {
  u32 v = ir_new(F, i);
  fwd_grow(), Home[v] = home;
  return v;
}

static u32 new_const(u8 ty, u128 x) {
  x &= ty_mask(ty);
  u32 v = new_ins((Ins){.op = OP_CONST, .ty = ty, .imm = (u64)x, .hi = (u64)(x >> 64)}, 0);
  vpush(Fresh, v);
  return v;
}

static u32 new_undef(u8 ty, u32 ct) {
  if (ty != T_NAT) return new_const(ty, 0);
  u32 v = new_ins((Ins){.op = OP_NATIVE, .ty = ty, .ct = ct, .flags = IF_PURE,
    .text = xfmt("(%s){0}", M->ct.p[ct].name)}, 0);
  vpush(Fresh, v);
  return v;
}

static u32 term_of(u32 b) { return F->blk.p[b].ins.p[F->blk.p[b].ins.n - 1]; }

static void insert_before_term(u32 b, u32 v) {
  VecU *l = &F->blk.p[b].ins;
  u32 t = l->p[l->n - 1];
  l->p[l->n - 1] = v, vpush(*l, t), Home[v] = b;
}

static void insert_front(u32 b, u32 v) {
  VecU *l = &F->blk.p[b].ins;
  vpush(*l, 0), memmove(l->p + 1, l->p, (l->n - 1) * sizeof *l->p), l->p[0] = v, Home[v] = b;
}

static void order_blocks(void) {
  const u32 *s;
  Nblk = F->blk.n;
  Num = xalloc(Num, Nblk * sizeof *Num), Rpo.n = 0;
  VecU st = {0}, at = {0};
  for (u32 b = 0; b < Nblk; b++) Num[b] = NONE;
  vpush(st, 0), vpush(at, 0), Num[0] = 0;
  while (st.n) {
    u32 b = st.p[st.n - 1], n = ir_succ(F, b, &s), k = at.p[at.n - 1]++;
    if (k >= n) { vpush(Rpo, b), st.n--, at.n--; continue; }
    if (Num[s[k]] == NONE) { u32 t = s[k]; Num[t] = 0, vpush(st, t), vpush(at, 0); }
  }
  for (u32 i = 0; i < Rpo.n / 2; i++) { u32 t = Rpo.p[i]; Rpo.p[i] = Rpo.p[Rpo.n - 1 - i], Rpo.p[Rpo.n - 1 - i] = t; }
  for (u32 i = 0; i < Rpo.n; i++) Num[Rpo.p[i]] = i;
  free(st.p), free(at.p);
}

static u32 meet(u32 a, u32 b) {
  while (a != b) {
    while (Num[a] > Num[b]) a = Idom[a];
    while (Num[b] > Num[a]) b = Idom[b];
  }
  return a;
}

static void find_doms(void) {
  ir_preds(F), order_blocks();
  Idom = xalloc(Idom, Nblk * sizeof *Idom), Tin = xalloc(Tin, Nblk * sizeof *Tin), Tout = xalloc(Tout, Nblk * sizeof *Tout);
  for (u32 b = 0; b < Nblk; b++) Idom[b] = NONE, Tin[b] = Tout[b] = 0;
  Idom[0] = 0;
  for (bool again = true; again;) {
    again = false;
    for (u32 i = 1; i < Rpo.n; i++) {
      u32 b = Rpo.p[i], d = NONE;
      VecU *p = &F->blk.p[b].pred;
      for (u32 k = 0; k < p->n; k++) if (Num[p->p[k]] != NONE && Idom[p->p[k]] != NONE) d = d == NONE ? p->p[k] : meet(d, p->p[k]);
      if (d != Idom[b]) Idom[b] = d, again = true;
    }
  }
  u32 *size = xalloc(NULL, Nblk * sizeof *size), *next = xalloc(NULL, Nblk * sizeof *next);
  for (u32 b = 0; b < Nblk; b++) size[b] = 1;
  for (u32 i = Rpo.n; i-- > 1;) size[Idom[Rpo.p[i]]] += size[Rpo.p[i]];
  Tin[0] = 1, Tout[0] = 1 + size[0], next[0] = 2;
  for (u32 i = 1; i < Rpo.n; i++) {
    u32 b = Rpo.p[i], d = Idom[b];
    Tin[b] = next[d], next[d] += size[b], next[b] = Tin[b] + 1, Tout[b] = Tin[b] + size[b];
  }
  free(size), free(next);
}

static bool dominates(u32 a, u32 b) { return Tin[a] <= Tin[b] && Tin[b] < Tout[a]; }

static void find_homes(void) {
  fwd_grow();
  for (u32 i = 0; i < F->ins.n; i++) Home[i] = NONE;
  for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) Home[F->blk.p[b].ins.p[k]] = b;
}

static u32 phi_find(const Ins *i, u32 pred) {
  for (u32 k = 0; k < i->nlist; k += 2) if (F->pool.p[i->list + k] == pred) return i->list + k + 1;
  return NONE;
}

static void phi_drop(u32 b, u32 pred) {
  VecU *l = &F->blk.p[b].ins;
  for (u32 k = 0; k < l->n && F->ins.p[l->p[k]].op == OP_PHI; k++) {
    Ins *i = F->ins.p + l->p[k];
    u32 at = phi_find(i, pred);
    if (at == NONE) continue;
    F->pool.p[at - 1] = F->pool.p[i->list + i->nlist - 2], F->pool.p[at] = F->pool.p[i->list + i->nlist - 1];
    i->nlist -= 2;
  }
}

static void phi_rename(u32 b, u32 from, u32 to) {
  VecU *l = &F->blk.p[b].ins;
  for (u32 k = 0; k < l->n && F->ins.p[l->p[k]].op == OP_PHI; k++) {
    u32 at = phi_find(F->ins.p + l->p[k], from);
    if (at != NONE) F->pool.p[at - 1] = to;
  }
}

static void phi_add(u32 v, u32 pred, u32 value) {
  VecU l = {0};
  for (u32 k = 0; k < F->ins.p[v].nlist; k++) vpush(l, F->pool.p[F->ins.p[v].list + k]);
  vpush(l, pred), vpush(l, value);
  F->ins.p[v].list = ir_list(F, l.p, l.n), F->ins.p[v].nlist = l.n;
  free(l.p);
}

static void retarget(u32 b, u32 from, u32 to) {
  Ins *t = F->ins.p + term_of(b);
  if (t->t[0] == from) t->t[0] = to;
  if (t->op == OP_BR && t->t[1] == from) t->t[1] = to;
  if (t->op == OP_SWITCH) for (u32 k = 1; k < t->nlist; k += 2) if (F->pool.p[t->list + k] == from) F->pool.p[t->list + k] = to;
}

static void make_jump(u32 b, u32 to) {
  const u32 *s;
  VecU old = {0};
  for (u32 n = ir_succ(F, b, &s), k = 0; k < n; k++) vpush(old, s[k]);
  Ins *t = F->ins.p + term_of(b);
  t->op = OP_JMP, t->a = 0, t->t[0] = to, t->list = t->nlist = 0;
  for (u32 k = 0; k < old.n; k++) if (old.p[k] != to) phi_drop(old.p[k], b);
  free(old.p), Changed = true;
}

static bool const_of(u32 v, u128 *x) {
  const Ins *i = F->ins.p + v;
  if (i->op != OP_CONST || !ty_int(i->ty)) return false;
  *x = (i->imm | (u128)i->hi << 64) & ty_mask(i->ty);
  return true;
}

static void fold_terms(void) {
  for (u32 b = 0; b < F->blk.n; b++) {
    if (!F->blk.p[b].ins.n) continue;
    Ins *t = F->ins.p + term_of(b);
    u128 x;
    if (t->op == OP_BR) {
      if (t->t[0] == t->t[1]) make_jump(b, t->t[0]);
      else if (const_of(t->a, &x)) make_jump(b, t->t[!x]);
    } else if (t->op == OP_SWITCH) {
      u32 n = 0;
      if (const_of(t->a, &x)) {
        u32 to = t->t[0];
        for (u32 k = 0; k < t->nlist; k += 2)
          if ((F->cases.p[F->pool.p[t->list + k]] & (u64)ty_mask(F->ins.p[t->a].ty)) == x) { to = F->pool.p[t->list + k + 1]; break; }
        make_jump(b, to);
        continue;
      }
      for (u32 k = 0; k < t->nlist; k += 2)
        if (F->pool.p[t->list + k + 1] != t->t[0])
          F->pool.p[t->list + n] = F->pool.p[t->list + k], F->pool.p[t->list + n + 1] = F->pool.p[t->list + k + 1], n += 2;
      t->nlist = n;
      if (!n) make_jump(b, t->t[0]);
    }
  }
}

static void drop_unreachable(void) {
  const u32 *s;
  order_blocks();
  for (u32 b = 0; b < Nblk; b++) if (Num[b] == NONE && F->blk.p[b].ins.n) {
    VecU out = {0};
    for (u32 n = ir_succ(F, b, &s), k = 0; k < n; k++) vpush(out, s[k]);
    for (u32 k = 0; k < out.n; k++) if (Num[out.p[k]] != NONE) phi_drop(out.p[k], b);
    free(out.p);
  }
  for (u32 b = 0; b < Nblk; b++) if (Num[b] == NONE && F->blk.p[b].ins.n) {
    for (u32 k = 0; k < F->blk.p[b].ins.n; k++) F->ins.p[F->blk.p[b].ins.p[k]].op = OP_NOP;
    F->blk.p[b].ins.n = 0, Changed = true;
  }
}

static void simplify_phis(void) {
  for (bool again = true; again;) {
    again = false;
    for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
      u32 v = F->blk.p[b].ins.p[k], same = 0;
      Ins *i = F->ins.p + v;
      if (i->op == OP_NOP) continue;
      if (i->op != OP_PHI) break;
      bool ok = true;
      for (u32 j = 1; ok && j < i->nlist; j += 2) {
        u32 u = live(F->pool.p[i->list + j]);
        if (u == v || u == same) continue;
        if (same) ok = false;
        same = u;
      }
      if (ok && same) replace_with(v, same), again = true;
    }
  }
  commit();
}

static void merge_blocks(void) {
  const u32 *s;
  ir_preds(F);
  for (u32 b = 0; b < F->blk.n; b++) while (F->blk.p[b].ins.n) {
    Ins *t = F->ins.p + term_of(b);
    if (t->op != OP_JMP) break;
    u32 c = t->t[0];
    Block *d = F->blk.p + c;
    if (c == b || !c || d->pred.n != 1) break;
    for (u32 k = 0; k < d->ins.n; k++) {
      Ins *i = F->ins.p + d->ins.p[k];
      if (i->op == OP_PHI) replace_with(d->ins.p[k], F->pool.p[i->list + 1]);
    }
    VecU *l = &F->blk.p[b].ins;
    t->op = OP_NOP, l->n--;
    for (u32 k = 0; k < d->ins.n; k++) if (F->ins.p[d->ins.p[k]].op != OP_NOP) vpush(*l, d->ins.p[k]);
    d->ins.n = 0, Changed = true;
    VecU out = {0};
    for (u32 n = ir_succ(F, b, &s), k = 0; k < n; k++) vpush(out, s[k]);
    for (u32 k = 0; k < out.n; k++) {
      phi_rename(out.p[k], c, b);
      VecU *p = &F->blk.p[out.p[k]].pred;
      for (u32 j = 0; j < p->n; j++) if (p->p[j] == c) p->p[j] = b;
    }
    free(out.p);
  }
  commit();
}

static void skip_empty(void) {
  ir_preds(F);
  for (u32 b = 1; b < F->blk.n; b++) {
    if (F->blk.p[b].ins.n != 1) continue;
    Ins *t = F->ins.p + term_of(b);
    if (t->op != OP_JMP || t->t[0] == b) continue;
    u32 to = t->t[0];
    VecU *p = &F->blk.p[b].pred, *q = &F->blk.p[to].pred;
    bool ok = p->n > 0;
    for (u32 k = 0; ok && k < p->n; k++) {
      bool both = false;
      for (u32 j = 0; j < q->n; j++) both |= q->p[j] == p->p[k];
      if (!both) continue;
      VecU *l = &F->blk.p[to].ins;
      for (u32 j = 0; j < l->n && F->ins.p[l->p[j]].op == OP_PHI; j++)
        ok &= F->pool.p[phi_find(F->ins.p + l->p[j], b)] == F->pool.p[phi_find(F->ins.p + l->p[j], p->p[k])];
    }
    if (!ok) continue;
    for (u32 j = 0; j < F->blk.p[to].ins.n && F->ins.p[F->blk.p[to].ins.p[j]].op == OP_PHI; j++) {
      u32 v = F->blk.p[to].ins.p[j], x = F->pool.p[phi_find(F->ins.p + v, b)];
      for (u32 k = 0; k < p->n; k++) if (phi_find(F->ins.p + v, p->p[k]) == NONE) phi_add(v, p->p[k], x);
    }
    phi_drop(to, b);
    for (u32 k = 0; k < p->n; k++) retarget(p->p[k], b, to);
    F->ins.p[term_of(b)].op = OP_NOP, F->blk.p[b].ins.n = 0, Changed = true;
    ir_preds(F);
  }
}

static void compact(void) {
  u32 n = 0, *map = xalloc(NULL, F->blk.n * sizeof *map);
  for (u32 b = 0; b < F->blk.n; b++) map[b] = F->blk.p[b].ins.n ? n++ : NONE;
  for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
    Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
    if (i->op == OP_PHI) for (u32 j = 0; j < i->nlist; j += 2) F->pool.p[i->list + j] = map[F->pool.p[i->list + j]];
    if (i->op == OP_JMP || i->op == OP_BR || i->op == OP_SWITCH) i->t[0] = map[i->t[0]];
    if (i->op == OP_BR) i->t[1] = map[i->t[1]];
    if (i->op == OP_SWITCH) for (u32 j = 1; j < i->nlist; j += 2) F->pool.p[i->list + j] = map[F->pool.p[i->list + j]];
  }
  for (u32 b = 0; b < F->blk.n; b++) {
    if (map[b] == NONE) { free(F->blk.p[b].ins.p), free(F->blk.p[b].pred.p); continue; }
    F->blk.p[map[b]] = F->blk.p[b];
  }
  F->blk.n = n, free(map);
}

static void clean_cfg(void) {
  do {
    Changed = false;
    fold_terms(), drop_unreachable(), simplify_phis(), merge_blocks(), skip_empty();
  } while (Changed);
  compact(), ir_preds(F);
}

static u32 *Def, *In, Vty, Vct;
static VecU Made;

static u32 read_in(u32 b);

static u32 read_out(u32 b) { return Def[b] ? Def[b] : read_in(b); }

static u32 read_in(u32 b) {
  VecU path = {0};
  u32 v = 0;
  for (;; b = F->blk.p[b].pred.p[0]) {
    if (path.n && Def[b]) { v = Def[b]; break; }
    if (In[b]) { v = In[b]; break; }
    vpush(path, b);
    if (F->blk.p[b].pred.n != 1) break;
    if (path.n > F->blk.n) break;
  }
  if (!v) {
    if (!F->blk.p[b].pred.n) v = new_undef((u8)Vty, Vct);
    else v = new_ins((Ins){.op = OP_PHI, .ty = (u8)Vty, .ct = Vct}, b), vpush(Made, v), vpush(Made, b);
  }
  for (u32 k = 0; k < path.n; k++) In[path.p[k]] = v;
  free(path.p);
  return v;
}

static void ssa_begin(u8 ty, u32 ct) {
  Def = xalloc(Def, F->blk.n * sizeof *Def), In = xalloc(In, F->blk.n * sizeof *In);
  memset(Def, 0, F->blk.n * sizeof *Def), memset(In, 0, F->blk.n * sizeof *In);
  Vty = ty, Vct = ct, Made.n = 0;
}

static void ssa_end(void) {
  for (u32 k = 0; k < Made.n; k += 2) {
    u32 v = Made.p[k], b = Made.p[k + 1];
    VecU l = {0};
    for (u32 j = 0; j < F->blk.p[b].pred.n; j++) {
      u32 p = F->blk.p[b].pred.p[j], x = read_out(p);
      vpush(l, p), vpush(l, x);
    }
    F->ins.p[v].list = ir_list(F, l.p, l.n), F->ins.p[v].nlist = l.n;
    insert_front(b, v), free(l.p);
  }
}

static void ssa_fix(u32 v, const u32 *block, const u32 *def, u32 n, bool old) {
  ssa_begin(F->ins.p[v].ty, F->ins.p[v].ct);
  for (u32 k = 0; k < n; k++) Def[block[k]] = def[k];
  u32 nb = F->blk.n;
  for (u32 b = 0; b < nb; b++) {
    VecU l = {0};
    for (u32 k = 0; k < F->blk.p[b].ins.n; k++) vpush(l, F->blk.p[b].ins.p[k]);
    u32 own = 0;
    for (u32 k = 0; k < l.n; k++) {
      Ins *i = F->ins.p + l.p[k];
      if (i->op == OP_PHI) {
        for (u32 j = 0; j < i->nlist; j += 2) if (F->pool.p[i->list + j + 1] == v) {
          u32 at = i->list + j, x = read_out(F->pool.p[at]);
          F->pool.p[at + 1] = x, i = F->ins.p + l.p[k];
        }
      } else if (own != v) {
        u32 c = uses(i), hit = 0;
        for (u32 j = 0; j < c; j++) hit += *Use[j] == v;
        if (hit) {
          u32 x = own ? own : read_in(b);
          c = uses(F->ins.p + l.p[k]);
          for (u32 j = 0; j < c; j++) if (*Use[j] == v) *Use[j] = x;
        }
      }
      for (u32 j = 0; j < n; j++) if (l.p[k] == def[j] && (!old || def[j] == v)) own = l.p[k];
    }
    free(l.p);
  }
  ssa_end();
}

static Place *Pl;
static bool *Esc;

static void find_places(void) {
  Pl = xalloc(Pl, F->ins.n * sizeof *Pl), Esc = xalloc(Esc, F->ins.n * sizeof *Esc);
  memset(Pl, 0, F->ins.n * sizeof *Pl), memset(Esc, 0, F->ins.n * sizeof *Esc);
  order_blocks();
  for (u32 r = 0; r < Rpo.n; r++) for (u32 k = 0, b = Rpo.p[r]; k < F->blk.p[b].ins.n; k++) {
    u32 v = F->blk.p[b].ins.p[k];
    Ins *i = F->ins.p + v;
    u128 x;
    if (i->op == OP_SLOT) Pl[v] = (Place){v, 0};
    else if (i->op == OP_COPY) Pl[v] = Pl[i->a];
    else if (i->op == OP_PADD && Pl[i->a].slot && const_of(i->b, &x)) Pl[v] = (Place){Pl[i->a].slot, Pl[i->a].off + (i64)x};
  }
}

static bool in_slot(u32 v, u64 size) {
  Place p = Pl[v];
  return p.off >= 0 && (u64)p.off + size <= F->ins.p[p.slot].imm;
}

static void find_escapes(void) {
  for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
    u32 v = F->blk.p[b].ins.p[k];
    Ins *i = F->ins.p + v;
    for (u32 n = uses(i), j = 0; j < n; j++) {
      u32 u = *Use[j], s = Pl[u].slot;
      if (!s) continue;
      bool ok = Pl[v].slot == s;
      if (i->op == OP_LOAD) ok = !(i->flags & IF_VOLATILE) && in_slot(u, ty_size(M, i));
      if (i->op == OP_STORE) ok = Use[j] == &i->a && !(i->flags & IF_VOLATILE) && in_slot(u, ty_size(M, F->ins.p + i->b));
      if (i->op == OP_MCOPY || i->op == OP_MSET) ok = !(i->flags & IF_VOLATILE) && i->imm <= 512 && in_slot(u, i->imm);
      if (!ok) Esc[s] = true;
    }
  }
}

static bool piece_add(Pieces *l, u32 off, u32 size, u8 ty, u32 ct, bool mem) {
  bool grew = false;
  for (u32 k = 0; k < l->n; k++) {
    Piece *p = l->p + k;
    if (p->off >= off + size || off >= p->off + p->size) continue;
    if (p->off == off && p->size == size) {
      if (mem && !p->mem) return p->mem = true;
      return grew;
    }
    u32 lo = MIN(off, p->off), hi = MAX(off + size, p->off + p->size);
    if (p->mem && lo == p->off && hi == p->off + p->size) return grew;
    *p = l->p[--l->n], off = lo, size = hi - lo, ty = T_VOID, mem = grew = true, k = NONE;
  }
  vpush(*l, ((Piece){off, size, ct, ty, mem, 0}));
  return true;
}

static bool pieces_cover(Pieces *l, u32 off, u32 size) {
  bool grew = false;
  for (u32 at = off, end = off + size; at < end;) {
    u32 k = 0, stop = end;
    for (; k < l->n; k++) {
      if (l->p[k].off <= at && at < l->p[k].off + l->p[k].size) break;
      if (l->p[k].off > at) stop = MIN(stop, l->p[k].off);
    }
    if (k < l->n) {
      if (l->p[k].off < off || l->p[k].off + l->p[k].size > end) return piece_add(l, off, size, T_VOID, 0, true);
      at = l->p[k].off + l->p[k].size;
      continue;
    }
    u32 w = 8;
    while (w > stop - at || at % w) w /= 2;
    piece_add(l, at, w, w == 8 ? T_I64 : w == 4 ? T_I32 : w == 2 ? T_I16 : T_I8, 0, false);
    grew = true, at += w;
  }
  return grew;
}

static bool pieces_mirror(Pieces *to, u32 toff, const Pieces *from, u32 foff, u32 size) {
  bool grew = false;
  for (u32 k = 0; k < from->n; k++) {
    Piece p = from->p[k];
    u32 lo = MAX(p.off, foff), hi = MIN(p.off + p.size, foff + size);
    if (lo >= hi) continue;
    if (lo != p.off || hi != p.off + p.size) p.ty = T_VOID, p.mem = true;
    grew |= piece_add(to, lo - foff + toff, hi - lo, p.ty, p.ct, p.mem);
  }
  return grew;
}

static int piece_order(const void *a, const void *b) {
  u32 x = ((const Piece *)a)->off, y = ((const Piece *)b)->off;
  return (x > y) - (x < y);
}

static u32 emit(VecU *l, Ins i, u32 home) {
  u32 v = new_ins(i, home);
  vpush(*l, v);
  return v;
}

static u32 emit_const(u8 ty, u128 x) { return new_const(ty, x); }

static u32 emit_at(VecU *l, u32 p, u64 off, u32 b) {
  return off ? emit(l, (Ins){.op = OP_PADD, .ty = T_PTR, .a = p, .b = emit_const(T_I64, off)}, b) : p;
}

static u32 emit_cast(VecU *l, u32 v, u8 ty, u32 ct, u32 b) {
  Ins *i = F->ins.p + v;
  if (i->ty == ty && (ty != T_NAT || i->ct == ct)) return v;
  u8 op = i->ty == T_PTR && ty == T_I64 ? OP_P2I : i->ty == T_I64 && ty == T_PTR ? OP_I2P : OP_BITCAST;
  if (i->ty == T_PTR && op == OP_BITCAST) v = emit(l, (Ins){.op = OP_P2I, .ty = T_I64, .a = v}, b);
  if (ty == T_PTR && op == OP_BITCAST) {
    v = emit(l, (Ins){.op = OP_BITCAST, .ty = T_I64, .a = v}, b);
    return emit(l, (Ins){.op = OP_I2P, .ty = T_PTR, .a = v}, b);
  }
  return emit(l, (Ins){.op = op, .ty = ty, .ct = ct, .a = v}, b);
}

static u32 piece_at(const Pieces *l, u32 off, u32 size) {
  for (u32 k = 0; k < l->n; k++) if (l->p[k].off <= off && off + size <= l->p[k].off + l->p[k].size) return k;
  die("internal: no piece at %u+%u", off, size);
}

static void split_copy(VecU *l, Ins i, Pieces *pc, u32 b) {
  Place d = Pl[i.a], s = i.op == OP_MCOPY ? Pl[i.b] : (Place){0};
  if (d.slot && Esc[d.slot]) d.slot = 0;
  if (s.slot && Esc[s.slot]) s.slot = 0;
  Pieces *by = d.slot ? pc + d.slot : pc + s.slot;
  u32 from = (u32)(d.slot ? d.off : s.off);
  for (u32 k = 0; k < by->n; k++) {
    Piece p = by->p[k];
    u32 lo = MAX(p.off, from), hi = MIN(p.off + p.size, from + (u32)i.imm);
    if (lo >= hi) continue;
    p.off = lo, p.size = hi - lo;
    u32 at = p.off - from, dst = d.slot ? 0 : emit_at(l, i.a, at, b), src = 0, dal = 0, sal = 0;
    if (d.slot) {
      Piece *q = pc[d.slot].p + piece_at(pc + d.slot, (u32)d.off + at, p.size);
      dst = emit_at(l, q->slot, (u32)d.off + at - q->off, b);
    } else dal = i.align ? i.align : 1;
    if (i.op == OP_MSET) {
      if (p.mem) emit(l, (Ins){.op = OP_MSET, .a = dst, .imm = p.size, .hi = i.hi, .align = 1}, b);
      else {
        u128 x = 0;
        for (u32 j = 0; j < 16; j++) x = x << 8 | (u8)i.hi;
        u32 v = p.ty == T_NAT ? new_undef(T_NAT, p.ct) : new_const(p.ty, x);
        emit(l, (Ins){.op = OP_STORE, .a = dst, .b = v, .align = 1}, b);
      }
      continue;
    }
    if (s.slot) {
      Piece *q = pc[s.slot].p + piece_at(pc + s.slot, (u32)s.off + at, p.size);
      src = emit_at(l, q->slot, (u32)s.off + at - q->off, b);
    } else src = emit_at(l, i.b, at, b), sal = i.align ? i.align : 1;
    u32 al = MAX(dal, sal) ? MAX(dal, sal) : 1;
    while (al > 1 && at % al) al /= 2;
    if (p.mem) emit(l, (Ins){.op = OP_MCOPY, .a = dst, .b = src, .imm = p.size, .align = 1}, b);
    else {
      u32 v = emit(l, (Ins){.op = OP_LOAD, .ty = p.ty, .ct = p.ct, .a = src, .align = al}, b);
      emit(l, (Ins){.op = OP_STORE, .a = dst, .b = v, .align = al}, b);
    }
  }
}

static void split_slots(void) {
  u32 n0 = F->ins.n;
  VecU slots = {0};
  for (u32 k = 0; k < F->blk.p[0].ins.n; k++) if (F->ins.p[F->blk.p[0].ins.p[k]].op == OP_SLOT) vpush(slots, F->blk.p[0].ins.p[k]);
  if (!slots.n) return;
  find_places(), find_escapes();
  Pieces *pc = xalloc(NULL, n0 * sizeof *pc);
  memset(pc, 0, n0 * sizeof *pc);
  for (bool again = true; again;) {
    again = false;
    for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
      Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
      if (i->op != OP_LOAD && i->op != OP_STORE && i->op != OP_MCOPY && i->op != OP_MSET) continue;
      Place d = Pl[i->a], s = i->op == OP_MCOPY ? Pl[i->b] : (Place){0};
      if (d.slot && Esc[d.slot]) d.slot = 0;
      if (s.slot && Esc[s.slot]) s.slot = 0;
      if (i->op == OP_LOAD || i->op == OP_STORE) {
        const Ins *t = i->op == OP_LOAD ? i : F->ins.p + i->b;
        if (d.slot) again |= piece_add(pc + d.slot, (u32)d.off, ty_size(M, t), t->ty, t->ct, false);
        continue;
      }
      u32 size = (u32)i->imm;
      if (d.slot && s.slot && d.slot != s.slot) {
        again |= pieces_mirror(pc + d.slot, (u32)d.off, pc + s.slot, (u32)s.off, size);
        again |= pieces_mirror(pc + s.slot, (u32)s.off, pc + d.slot, (u32)d.off, size);
      } else if (d.slot && d.slot == s.slot) again |= piece_add(pc + d.slot, 0, (u32)F->ins.p[d.slot].imm, T_VOID, 0, true);
      if (i->op == OP_MSET && d.slot && i->hi)
        for (u32 j = 0; j < pc[d.slot].n; j++) if (pc[d.slot].p[j].ty == T_NAT) again |= !pc[d.slot].p[j].mem, pc[d.slot].p[j].mem = true;
      if (d.slot) again |= pieces_cover(pc + d.slot, (u32)d.off, size);
      if (s.slot) again |= pieces_cover(pc + s.slot, (u32)s.off, size);
    }
  }
  VecU fresh = {0};
  for (u32 k = 0; k < slots.n; k++) {
    u32 s = slots.p[k];
    if (Esc[s]) continue;
    qsort(pc[s].p, pc[s].n, sizeof *pc[s].p, piece_order);
    for (u32 j = 0; j < pc[s].n; j++) {
      Piece *p = pc[s].p + j;
      u32 al = MAX(F->ins.p[s].align, 1);
      while (al > 1 && p->off % al) al /= 2;
      p->slot = emit(&fresh, (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = p->size, .align = al}, 0);
    }
  }
  for (u32 b = 0; b < F->blk.n; b++) {
    VecU l = {0}, old = F->blk.p[b].ins;
    for (u32 k = 0; k < old.n; k++) {
      Ins i = F->ins.p[old.p[k]];
      bool mem = i.op == OP_LOAD || i.op == OP_STORE;
      if ((mem || i.op == OP_MCOPY || i.op == OP_MSET) && ((Pl[i.a].slot && !Esc[Pl[i.a].slot]) ||
          (i.op == OP_MCOPY && Pl[i.b].slot && !Esc[Pl[i.b].slot]))) {
        if (!mem) { split_copy(&l, i, pc, b); continue; }
        Place d = Pl[i.a];
        const Ins *t = i.op == OP_LOAD ? &i : F->ins.p + i.b;
        Piece *p = pc[d.slot].p + piece_at(pc + d.slot, (u32)d.off, ty_size(M, t));
        u32 at = emit_at(&l, p->slot, (u32)d.off - p->off, b);
        F->ins.p[old.p[k]].a = at;
      }
      vpush(l, old.p[k]);
    }
    F->blk.p[b].ins = l, free(old.p);
  }
  for (u32 k = 0; k < fresh.n; k++) vpush(Fresh, fresh.p[k]);
  commit();
  bool *var = xalloc(NULL, F->ins.n);
  memset(var, 0, F->ins.n);
  for (u32 k = 0; k < slots.n; k++) if (!Esc[slots.p[k]]) for (u32 j = 0; j < pc[slots.p[k]].n; j++) {
    Piece *p = pc[slots.p[k]].p + j;
    if (!p->mem && p->ty) var[p->slot] = true;
  }
  ir_preds(F);
  for (u32 k = 0; k < slots.n; k++) if (!Esc[slots.p[k]]) for (u32 j = 0; j < pc[slots.p[k]].n; j++) {
    Piece *p = pc[slots.p[k]].p + j;
    if (!var[p->slot]) continue;
    ssa_begin(p->ty, p->ct);
    VecU at = {0};
    for (u32 b = 0; b < F->blk.n; b++) {
      bool hit = false;
      for (u32 q = 0; q < F->blk.p[b].ins.n; q++) {
        Ins *i = F->ins.p + F->blk.p[b].ins.p[q];
        if ((i->op != OP_LOAD && i->op != OP_STORE) || i->a != p->slot) continue;
        hit = true;
      }
      if (hit) vpush(at, b);
    }
    for (u32 z = 0; z < at.n; z++) {
      u32 b = at.p[z];
      VecU l = {0}, old = F->blk.p[b].ins;
      for (u32 q = 0; q < old.n; q++) {
        if (F->ins.p[old.p[q]].op == OP_STORE && F->ins.p[old.p[q]].a == p->slot) {
          u32 x = emit_cast(&l, live(F->ins.p[old.p[q]].b), p->ty, p->ct, b);
          F->ins.p[old.p[q]].b = Def[b] = x;
        }
        vpush(l, old.p[q]);
      }
      F->blk.p[b].ins = l, free(old.p);
    }
    for (u32 z = 0; z < at.n; z++) {
      u32 b = at.p[z], cur = 0;
      VecU l = {0}, old = F->blk.p[b].ins;
      for (u32 q = 0; q < old.n; q++) {
        u32 v = old.p[q];
        Ins i = F->ins.p[v];
        if (i.a != p->slot || (i.op != OP_LOAD && i.op != OP_STORE)) { vpush(l, v); continue; }
        if (i.op == OP_STORE) {
          cur = live(i.b), F->ins.p[v].op = OP_NOP;
          continue;
        }
        if (!cur) cur = read_in(b);
        replace_with(v, emit_cast(&l, cur, i.ty, i.ct, b));
      }
      F->blk.p[b].ins = l, free(old.p);
    }
    free(at.p), ssa_end();
  }
  for (u32 s = 0; s < n0; s++) free(pc[s].p);
  free(pc), free(var), free(slots.p), free(fresh.p);
  commit();
}

static u128 sext(u128 x, u32 w) {
  if (w >= 128) return x;
  u128 top = (u128)1 << (w - 1);
  return ((x & (((u128)1 << w) - 1)) ^ top) - top;
}

static bool fold_int(u8 op, u32 w, u128 a, u128 b, u128 *r) {
  u128 mask = w >= 128 ? ~(u128)0 : ((u128)1 << w) - 1;
  __int128 sa = (__int128)sext(a, w), sb = (__int128)sext(b, w);
  bool least = a == (u128)1 << (w - 1) && b == mask;
  switch (op) {
  case OP_ADD: *r = a + b; break;
  case OP_SUB: *r = a - b; break;
  case OP_MUL: *r = a * b; break;
  case OP_UDIV: if (!b) return false; *r = a / b; break;
  case OP_UREM: if (!b) return false; *r = a % b; break;
  case OP_SDIV: if (!b || least) return false; *r = (u128)(sa / sb); break;
  case OP_SREM: if (!b || least) return false; *r = (u128)(sa % sb); break;
  case OP_AND: *r = a & b; break;
  case OP_OR: *r = a | b; break;
  case OP_XOR: *r = a ^ b; break;
  case OP_SHL: if (b >= w) return false; *r = a << b; break;
  case OP_LSHR: if (b >= w) return false; *r = a >> b; break;
  case OP_ASHR: if (b >= w) return false; *r = (u128)(sa >> b); break;
  case OP_EQ: *r = a == b; break;
  case OP_NE: *r = a != b; break;
  case OP_ULT: *r = a < b; break;
  case OP_ULE: *r = a <= b; break;
  case OP_SLT: *r = sa < sb; break;
  case OP_SLE: *r = sa <= sb; break;
  default: return false;
  }
  if (op < OP_EQ || op > OP_SLE) *r &= mask;
  return true;
}

static bool commutes(u8 op) {
  return op == OP_ADD || op == OP_MUL || op == OP_AND || op == OP_OR || op == OP_XOR || op == OP_EQ || op == OP_NE ||
         op == OP_FADD || op == OP_FMUL || op == OP_FEQ || op == OP_FNE;
}

static bool is_cmp(u8 op) { return (op >= OP_EQ && op <= OP_SLE) || (op >= OP_FEQ && op <= OP_FLE); }

static u8 cmp_not(u8 op) { return op == OP_EQ ? OP_NE : op == OP_NE ? OP_EQ : op == OP_FEQ ? OP_FNE : op == OP_FNE ? OP_FEQ : 0; }

static u32 log2_of(u128 x) {
  if (!x || x & (x - 1)) return NONE;
  u32 n = 0;
  while (x >>= 1) n++;
  return n;
}

static u32 simplify(u32 v) {
#define I (F->ins.p + v)
#define A (F->ins.p + I->a)
#define B (F->ins.p + I->b)
  u8 op = I->op, ty = I->ty;
  u128 a = 0, b = 0, r;
  bool ka = I->a && const_of(I->a, &a), kb = I->b && const_of(I->b, &b);
  if (op == OP_COPY) return I->a;
  if (op >= OP_ADD && op <= OP_SLE && op != OP_NEG && op != OP_NOT && I->a && I->b) {
    u32 w = ty_bits(A->ty);
    if (ka && kb && fold_int(op, w, a, b, &r)) return new_const(ty, r);
    if (ka && !kb && commutes(op)) {
      u32 t = I->a;
      I->a = I->b, I->b = t, b = a, ka = false, kb = true;
    }
    u128 mask = ty_mask(A->ty);
    if (kb && op == OP_SUB) I->op = op = OP_ADD, I->b = new_const(ty, b = (0 - b) & mask), Changed = true;
    if (kb) switch (op) {
    case OP_ADD: case OP_OR: case OP_XOR: case OP_SHL: case OP_LSHR: case OP_ASHR:
      if (!b) return I->a;
      if (op == OP_OR && b == mask) return I->b;
      break;
    case OP_MUL: if (!b) return I->b; if (b == 1) return I->a; break;
    case OP_AND: if (!b) return I->b; if (b == mask) return I->a; break;
    case OP_UDIV: case OP_SDIV: if (b == 1) return I->a; break;
    case OP_UREM: if (b == 1) return new_const(ty, 0); break;
    case OP_ULT: if (!b) return new_const(ty, 0); break;
    case OP_ULE: if (b == mask) return new_const(ty, 1); break;
    default: break;
    }
    if (kb && (op == OP_ADD || op == OP_AND || op == OP_OR || op == OP_XOR || op == OP_MUL) && A->op == op) {
      u128 c;
      if (const_of(A->b, &c) && fold_int(op, w, b, c, &r)) {
        u32 x = A->a, k = new_const(ty, r);
        I->a = x, I->b = k, Changed = true;
        return simplify(v);
      }
    }
    if (kb && op == OP_UDIV && log2_of(b) != NONE) {
      u32 k = new_const(ty, log2_of(b));
      I->op = OP_LSHR, I->b = k, Changed = true;
      return simplify(v);
    }
    if (kb && op == OP_UREM && log2_of(b) != NONE) {
      u32 k = new_const(ty, b - 1);
      I->op = OP_AND, I->b = k, Changed = true;
      return simplify(v);
    }
    if (I->a == I->b) switch (op) {
    case OP_SUB: case OP_XOR: case OP_NE: case OP_ULT: case OP_SLT: return new_const(ty, 0);
    case OP_AND: case OP_OR: return I->a;
    case OP_EQ: case OP_ULE: case OP_SLE: return new_const(ty, 1);
    default: break;
    }
    if (kb && !b && (op == OP_EQ || op == OP_NE)) {
      if (is_cmp(A->op)) {
        if (op == OP_NE) return I->a;
        u8 n = cmp_not(A->op), k = A->op;
        if (n) { u32 x = A->a, y = A->b; I->op = n, I->a = x, I->b = y, Changed = true; return simplify(v); }
        if (k >= OP_ULT && k <= OP_SLE) {
          u32 x = A->a, y = A->b;
          I->op = k == OP_ULT ? OP_ULE : k == OP_ULE ? OP_ULT : k == OP_SLT ? OP_SLE : OP_SLT;
          I->a = y, I->b = x, Changed = true;
          return simplify(v);
        }
      }
      if (A->op == OP_ZEXT || A->op == OP_SEXT) {
        u32 x = A->a, k = new_const(F->ins.p[x].ty, 0);
        I->a = x, I->b = k, Changed = true;
        return simplify(v);
      }
    }
    return v;
  }
  switch (op) {
  case OP_NEG: if (ka) return new_const(ty, 0 - a); if (A->op == OP_NEG) return A->a; break;
  case OP_NOT: if (ka) return new_const(ty, ~a); if (A->op == OP_NOT) return A->a; break;
  case OP_SELECT:
    if (ka) return a ? I->b : I->c;
    if (I->b == I->c) return I->b;
    if (A->op == OP_NE || A->op == OP_EQ) {
      u128 c;
      if (const_of(A->b, &c) && !c) {
        if (A->op == OP_EQ) { u32 t = I->b; I->b = I->c, I->c = t; }
        I->a = A->a, Changed = true;
        return simplify(v);
      }
    }
    break;
  case OP_TRUNC:
    if (ka) return new_const(ty, a);
    if (A->op == OP_TRUNC) { I->a = A->a, Changed = true; return simplify(v); }
    if (A->op == OP_ZEXT || A->op == OP_SEXT) {
      u8 from = F->ins.p[A->a].ty;
      if (from == ty) return A->a;
      I->op = ty_bits(from) > ty_bits(ty) ? OP_TRUNC : A->op, I->a = A->a, Changed = true;
      return simplify(v);
    }
    break;
  case OP_ZEXT:
    if (ka) return new_const(ty, a);
    if (A->op == OP_ZEXT) { I->a = A->a, Changed = true; return simplify(v); }
    if (A->op == OP_TRUNC && F->ins.p[A->a].ty == ty) {
      u32 k = new_const(ty, ty_mask(A->ty));
      I->op = OP_AND, I->a = A->a, I->b = k, Changed = true;
      return simplify(v);
    }
    break;
  case OP_SEXT:
    if (ka) return new_const(ty, sext(a, ty_bits(A->ty)));
    if (A->op == OP_SEXT || A->op == OP_ZEXT) { I->op = A->op, I->a = A->a, Changed = true; return simplify(v); }
    break;
  case OP_P2I: if (A->op == OP_I2P) return A->a; break;
  case OP_I2P: if (A->op == OP_P2I) return A->a; break;
  case OP_BITCAST:
    if (A->ty == ty && (ty != T_NAT || A->ct == I->ct)) return I->a;
    if (A->op == OP_CONST && ty != T_NAT) return new_const(ty, A->imm);
    if (A->op == OP_BITCAST) {
      const Ins *x = F->ins.p + A->a;
      if (x->ty == ty && (ty != T_NAT || x->ct == I->ct)) return A->a;
    }
    break;
  case OP_PADD:
    if (kb && !b) return I->a;
    if (kb && A->op == OP_PADD) {
      u128 c;
      if (const_of(A->b, &c)) {
        u32 k = new_const(T_I64, b + c);
        I->a = A->a, I->b = k, Changed = true;
        return simplify(v);
      }
    }
    if (kb && A->op == OP_ADDR) {
      I->op = OP_ADDR, I->sym = A->sym, I->imm = A->imm + (u64)b, I->a = I->b = 0, Changed = true;
      return v;
    }
    break;
  case OP_BR:
    if (A->op == OP_NE || A->op == OP_EQ) {
      u128 c;
      if (!const_of(A->b, &c) || c) break;
      if (A->op == OP_EQ) { u32 t = I->t[0]; I->t[0] = I->t[1], I->t[1] = t; if (I->flags & 48) I->flags ^= 48; }
      I->a = A->a, Changed = true;
      return simplify(v);
    }
    if (A->op == OP_ZEXT || A->op == OP_SEXT) { I->a = A->a, Changed = true; return simplify(v); }
    break;
  case OP_SWITCH:
    if (A->op == OP_ZEXT && ty_bits(F->ins.p[A->a].ty) >= 32) {
      u64 lim = (u64)ty_mask(F->ins.p[A->a].ty);
      bool ok = true;
      for (u32 k = 0; k < I->nlist; k += 2) ok &= F->cases.p[F->pool.p[I->list + k]] <= lim;
      if (ok) I->a = A->a, Changed = true;
    }
    break;
  default: break;
  }
  return v;
#undef I
#undef A
#undef B
}

static bool is_pure(const Ins *i) {
  if (i->op == OP_NATIVE) return i->flags & IF_PURE && !(i->flags & IF_READS);
  return (i->op >= OP_ADDR && i->op <= OP_I2P && i->op != OP_PHI) || i->op == OP_CONST;
}

static u64 hash_ins(const Ins *i) {
  u64 h = i->op | (u64)i->ty << 8 | (u64)i->ct << 16;
#define MIX(x) (h = (h ^ (x)) * 0x9e3779b97f4a7c15u, h ^= h >> 29)
  MIX(i->a), MIX(i->b), MIX(i->c), MIX(i->sym), MIX(i->imm), MIX(i->hi);
  for (u32 k = 0; k < i->nlist; k++) MIX(F->pool.p[i->list + k]);
  if (i->text) for (const char *s = i->text; *s; s++) MIX((u8)*s);
#undef MIX
  return h;
}

static bool same_ins(const Ins *a, const Ins *b) {
  if (a->op != b->op || a->ty != b->ty || a->ct != b->ct || a->a != b->a || a->b != b->b || a->c != b->c ||
      a->sym != b->sym || a->imm != b->imm || a->hi != b->hi || a->nlist != b->nlist) return false;
  if ((a->text || b->text) && (!a->text || !b->text || strcmp(a->text, b->text))) return false;
  for (u32 k = 0; k < a->nlist; k++) if (F->pool.p[a->list + k] != F->pool.p[b->list + k]) return false;
  return true;
}

typedef struct { u32 addr, size, value; } Cell;

static bool apart(u32 a, u32 an, u32 b, u32 bn) {
  i64 oa = 0, ob = 0;
  u128 x;
  while (F->ins.p[a].op == OP_PADD && const_of(F->ins.p[a].b, &x)) oa += (i64)x, a = F->ins.p[a].a;
  while (F->ins.p[b].op == OP_PADD && const_of(F->ins.p[b].b, &x)) ob += (i64)x, b = F->ins.p[b].a;
  const Ins *p = F->ins.p + a, *q = F->ins.p + b;
  bool same = a == b;
  if (p->op == OP_ADDR && q->op == OP_ADDR) {
    if (p->sym != q->sym) return false;
    same = true, oa += (i64)p->imm, ob += (i64)q->imm;
  }
  if (same) return oa + (i64)an <= ob || ob + (i64)bn <= oa;
  return (p->op == OP_SLOT && (q->op == OP_SLOT || q->op == OP_ADDR || q->op == OP_PARAM)) ||
         (q->op == OP_SLOT && (p->op == OP_ADDR || p->op == OP_PARAM));
}

static void number_values(void) {
  find_doms(), fwd_reset(), find_homes();
  u32 cap = 1;
  while (cap < F->ins.n * 2) cap *= 2;
  VecU chain = {0};
  u32 *head = xalloc(NULL, cap * sizeof *head);
  memset(head, 0, cap * sizeof *head);
  vpush(chain, 0), vpush(chain, 0);
  Vec(Cell) mem = {0};
  for (u32 r = 0; r < Rpo.n; r++) {
    u32 b = Rpo.p[r];
    mem.n = 0;
    for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
      u32 v = F->blk.p[b].ins.p[k];
      if (F->ins.p[v].op == OP_NOP) continue;
      each_use(F->ins.p + v, use_live);
      if (F->ins.p[v].op == OP_PHI) continue;
      u32 s = simplify(v);
      Ins *i = F->ins.p + v;
      if (s != v) { replace_with(v, s); continue; }
      each_use(i, use_live);
      if (i->op == OP_LOAD && !(i->flags & IF_VOLATILE)) {
        u32 j = 0;
        while (j < mem.n && !(mem.p[j].addr == i->a && F->ins.p[mem.p[j].value].ty == i->ty && F->ins.p[mem.p[j].value].ct == i->ct)) j++;
        if (j < mem.n) replace_with(v, mem.p[j].value);
        else vpush(mem, ((Cell){i->a, ty_size(M, i), v}));
        continue;
      }
      if (i->op == OP_STORE) {
        u32 n = 0, size = ty_size(M, F->ins.p + i->b);
        for (u32 j = 0; j < mem.n; j++) if (apart(mem.p[j].addr, mem.p[j].size, i->a, size)) mem.p[n++] = mem.p[j];
        mem.n = n;
        if (!(i->flags & IF_VOLATILE)) vpush(mem, ((Cell){i->a, size, i->b}));
        continue;
      }
      if (op_has_effect(i)) { if (!op_is_term(i->op)) mem.n = 0; continue; }
      if (!is_pure(i)) continue;
      u32 h = (u32)hash_ins(i) & (cap - 1), at = head[h];
      while (at && !(F->ins.p[chain.p[at]].op == i->op && same_ins(F->ins.p + chain.p[at], i) && dominates(Home[chain.p[at]], b))) at = chain.p[at + 1];
      if (at) { replace_with(v, chain.p[at]); continue; }
      vpush(chain, v), vpush(chain, head[h]), head[h] = chain.n - 2;
    }
  }
  free(head), free(chain.p), free(mem.p);
  commit();
}

static void drop_dead(void) {
  bool *keep = xalloc(NULL, F->ins.n);
  VecU work = {0};
  memset(keep, 0, F->ins.n);
  for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
    u32 v = F->blk.p[b].ins.p[k];
    if (op_has_effect(F->ins.p + v)) keep[v] = true, vpush(work, v);
  }
  while (work.n) {
    Ins *i = F->ins.p + work.p[--work.n];
    for (u32 n = uses(i), j = 0; j < n; j++) if (!keep[*Use[j]]) keep[*Use[j]] = true, vpush(work, *Use[j]);
  }
  for (u32 b = 0; b < F->blk.n; b++) {
    VecU *l = &F->blk.p[b].ins;
    u32 n = 0;
    for (u32 k = 0; k < l->n; k++) if (keep[l->p[k]]) l->p[n++] = l->p[k]; else F->ins.p[l->p[k]].op = OP_NOP;
    l->n = n;
  }
  free(keep), free(work.p);
}

static void drop_stores(void) {
  find_places(), find_escapes();
  bool *read = xalloc(NULL, F->ins.n);
  memset(read, 0, F->ins.n);
  for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
    Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
    if (i->op == OP_LOAD) read[Pl[i->a].slot] = true;
    if (i->op == OP_MCOPY) read[Pl[i->b].slot] = true;
  }
  for (u32 b = 0; b < F->blk.n; b++) for (u32 k = 0; k < F->blk.p[b].ins.n; k++) {
    Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
    if (i->op != OP_STORE && i->op != OP_MCOPY && i->op != OP_MSET) continue;
    u32 s = Pl[i->a].slot;
    if (s && !Esc[s] && !read[s] && !(i->flags & IF_VOLATILE)) i->op = OP_NOP, Changed = true;
  }
  free(read), commit();
}

static bool speculable(const Ins *i) {
  if (!is_pure(i)) return false;
  u128 x;
  if (i->op == OP_UDIV || i->op == OP_UREM) return const_of(i->b, &x) && x;
  if (i->op == OP_SDIV || i->op == OP_SREM) return const_of(i->b, &x) && x && x != ty_mask(i->ty);
  return true;
}

static u32 arm_cost(u32 b) {
  u32 n = 0;
  for (u32 k = 0; k + 1 < F->blk.p[b].ins.n; k++) {
    const Ins *i = F->ins.p + F->blk.p[b].ins.p[k];
    if (!speculable(i) || i->op == OP_PHI) return NONE;
    n += i->op == OP_UDIV || i->op == OP_SDIV || i->op == OP_UREM || i->op == OP_SREM || i->op == OP_NATIVE ? 8 :
         i->op != OP_CONST && i->op != OP_ADDR && i->op != OP_TRUNC && i->op != OP_PADD;
  }
  return n;
}

static void merge_arms(void) {
  for (bool again = true; again;) {
    again = false, ir_preds(F), fwd_reset();
    for (u32 a = 0; a < F->blk.n; a++) {
      if (!F->blk.p[a].ins.n) continue;
      Ins *t = F->ins.p + term_of(a);
      if (t->op != OP_BR || t->t[0] == t->t[1]) continue;
      u32 arm[2] = {t->t[0], t->t[1]}, join = NONE, cond = t->a, cost = 0;
      bool own[2];
      for (u32 k = 0; k < 2; k++) {
        const Block *x = F->blk.p + arm[k];
        own[k] = x->pred.n == 1 && F->ins.p[term_of(arm[k])].op == OP_JMP && arm_cost(arm[k]) != NONE && arm[k] != a;
      }
      u32 to[2] = {own[0] ? F->ins.p[term_of(arm[0])].t[0] : NONE, own[1] ? F->ins.p[term_of(arm[1])].t[0] : NONE};
      if (own[0] && own[1] && to[0] == to[1]) join = to[0];
      else if (own[0] && to[0] == arm[1]) join = arm[1], own[1] = false;
      else if (own[1] && to[1] == arm[0]) join = arm[0], own[0] = false;
      if (join == NONE || join == a || !join) continue;
      u32 phis = 0;
      VecU *jl = &F->blk.p[join].ins;
      while (phis < jl->n && F->ins.p[jl->p[phis]].op == OP_PHI) phis++;
      for (u32 k = 0; k < 2; k++) if (own[k]) cost += arm_cost(arm[k]);
      if (cost > 4 || phis > 2 || cost + phis > 5) continue;
      if (join == arm[0] || join == arm[1]) {
        if (own[0] == own[1]) continue;
      }
      for (u32 k = 0; k < 2; k++) if (own[k]) {
        VecU *l = &F->blk.p[arm[k]].ins;
        for (u32 j = 0; j + 1 < l->n; j++) insert_before_term(a, l->p[j]);
        F->ins.p[term_of(arm[k])].op = OP_NOP, l->n = 0;
      }
      u32 from[2] = {own[0] ? arm[0] : a, own[1] ? arm[1] : a}, sel[2];
      for (u32 k = 0; k < phis; k++) {
        const Ins *i = F->ins.p + F->blk.p[join].ins.p[k];
        u32 x = F->pool.p[phi_find(i, from[0])], y = F->pool.p[phi_find(i, from[1])];
        sel[k] = x;
        if (x == y) continue;
        sel[k] = new_ins((Ins){.op = OP_SELECT, .ty = i->ty, .ct = i->ct, .a = cond, .b = x, .c = y}, a);
        insert_before_term(a, sel[k]);
      }
      phi_drop(join, from[0]), phi_drop(join, from[1]);
      for (u32 k = 0; k < phis; k++) phi_add(F->blk.p[join].ins.p[k], a, sel[k]);
      t = F->ins.p + term_of(a);
      t->op = OP_JMP, t->a = 0, t->t[0] = join;
      again = true, ir_preds(F);
    }
    clean_cfg();
  }
}

static bool is_call(const Ins *i) { return i->op == OP_CALL || i->op == OP_ICALL; }

static u128 Trip;
static u32 TripPhi;

static bool trip_eval(u32 v, u128 *r, u32 deep) {
  const Ins *i = F->ins.p + v;
  u128 a, b;
  if (v == TripPhi) { *r = Trip; return true; }
  if (const_of(v, r)) return true;
  if (!deep || !i->a || i->op == OP_PHI || i->op == OP_LOAD) return false;
  if (!ty_int(F->ins.p[i->a].ty) || !trip_eval(i->a, &a, deep - 1)) return false;
  u32 w = ty_bits(F->ins.p[i->a].ty);
  if (i->op == OP_ZEXT) { *r = a; return true; }
  if (i->op == OP_TRUNC) { *r = a & ty_mask(i->ty); return true; }
  if (i->op == OP_SEXT) { *r = sext(a, w) & ty_mask(i->ty); return true; }
  if (i->op < OP_ADD || i->op > OP_SLE || !i->b || !trip_eval(i->b, &b, deep - 1)) return false;
  return fold_int(i->op, w, a, b, r);
}

static u32 trip_count(const Loop *l, const u32 *in, u32 id) {
  const Block *h = F->blk.p + l->head;
  if (h->pred.n != 2) return 0;
  u32 latch = in[h->pred.p[0]] == id ? h->pred.p[0] : h->pred.p[1], pre = latch == h->pred.p[0] ? h->pred.p[1] : h->pred.p[0];
  if (in[pre] == id) return 0;
  for (u32 q = 0; q < l->blk.n; q++) {
    u32 b = l->blk.p[q];
    const Ins *t = F->ins.p + term_of(b);
    if (t->op != OP_BR || !dominates(b, latch)) continue;
    bool stay0 = in[t->t[0]] == id, stay1 = in[t->t[1]] == id;
    if (stay0 == stay1) continue;
    for (u32 k = 0; k < h->ins.n && F->ins.p[h->ins.p[k]].op == OP_PHI; k++) {
      const Ins *phi = F->ins.p + h->ins.p[k];
      u32 a = phi_find(phi, pre), z = phi_find(phi, latch);
      if (a == NONE || z == NONE || !const_of(F->pool.p[a], &Trip)) continue;
      TripPhi = h->ins.p[k];
      for (u32 n = 1; n <= 64; n++) {
        u128 c, next;
        if (!trip_eval(t->a, &c, 6)) break;
        if ((c != 0) != stay0) return n;
        if (!trip_eval(F->pool.p[z], &next, 6)) break;
        Trip = next;
      }
    }
  }
  return 0;
}

static int loop_order(const void *a, const void *b) {
  const Loop *x = a, *y = b;
  if (x->blk.n != y->blk.n) return x->blk.n < y->blk.n ? 1 : -1;
  return (x->head > y->head) - (x->head < y->head);
}

static void find_loops(Loops *out) {
  find_doms();
  u32 *at = xalloc(NULL, Nblk * sizeof *at), *in = xalloc(NULL, Nblk * sizeof *in);
  for (u32 b = 0; b < Nblk; b++) at[b] = in[b] = NONE, F->blk.p[b].loop = NONE, F->blk.p[b].depth = 0, F->blk.p[b].hot = 0;
  out->n = 0;
  for (u32 r = 0; r < Rpo.n; r++) {
    u32 h = Rpo.p[r];
    VecU work = {0};
    for (u32 k = 0; k < F->blk.p[h].pred.n; k++) if (dominates(h, F->blk.p[h].pred.p[k])) vpush(work, F->blk.p[h].pred.p[k]);
    if (!work.n) continue;
    Loop l = {.head = h, .parent = NONE};
    at[h] = h, vpush(l.blk, h);
    while (work.n) {
      u32 b = work.p[--work.n];
      if (at[b] == h) continue;
      at[b] = h, vpush(l.blk, b);
      for (u32 k = 0; k < F->blk.p[b].pred.n; k++) vpush(work, F->blk.p[b].pred.p[k]);
    }
    vpush(*out, l), free(work.p);
  }
  if (out->n) qsort(out->p, out->n, sizeof *out->p, loop_order);
  for (u32 k = 0; k < out->n; k++) {
    Loop *l = out->p + k;
    l->parent = in[l->head], l->depth = l->parent == NONE ? 1 : out->p[l->parent].depth + 1;
    for (u32 j = 0; j < l->blk.n; j++) {
      u32 b = l->blk.p[j];
      in[b] = k, F->blk.p[b].loop = l->head, F->blk.p[b].depth = l->depth;
      l->size += F->blk.p[b].ins.n;
      for (u32 q = 0; q < F->blk.p[b].ins.n; q++) l->calls |= is_call(F->ins.p + F->blk.p[b].ins.p[q]);
    }
  }
  for (u32 k = 0; k < out->n; k++) {
    Loop *l = out->p + k;
    for (u32 b = 0; b < Nblk; b++) at[b] = NONE;
    for (u32 j = 0; j < l->blk.n; j++) at[l->blk.p[j]] = k;
    l->trip = trip_count(l, at, k);
    if (!l->calls && !(l->trip && l->trip <= 16 && l->depth == 1))
      for (u32 j = 0; j < l->blk.n; j++) F->blk.p[l->blk.p[j]].hot = 1;
  }
  free(at), free(in);
}

static void loops_free(Loops *l) {
  for (u32 k = 0; k < l->n; k++) free(l->p[k].blk.p);
  free(l->p), *l = (Loops){0};
}

u32 opt_edge(Fn *f, u32 from, u32 to) {
  F = f;
  u32 v = ir_new(F, (Ins){.op = OP_JMP, .t = {to}}), n = F->blk.n;
  vpush(F->blk, ((Block){.loop = NONE}));
  vpush(F->blk.p[n].ins, v), vpush(F->blk.p[n].pred, from);
  retarget(from, to, n), phi_rename(to, from, n);
  VecU *p = &F->blk.p[to].pred;
  for (u32 k = 0; k < p->n; k++) if (p->p[k] == from) p->p[k] = n;
  return n;
}

static u32 preheader(u32 h, const u32 *in, u32 id) {
  VecU out = {0};
  for (u32 k = 0; k < F->blk.p[h].pred.n; k++) if (in[F->blk.p[h].pred.p[k]] != id) vpush(out, F->blk.p[h].pred.p[k]);
  u32 p = NONE;
  if (out.n == 1) {
    p = out.p[0];
    if (F->ins.p[term_of(p)].op != OP_JMP) p = opt_edge(F, p, h);
  } else if (out.n) {
    p = F->blk.n;
    vpush(F->blk, ((Block){.loop = NONE}));
    fwd_grow();
    for (u32 k = 0; k < F->blk.p[h].ins.n && F->ins.p[F->blk.p[h].ins.p[k]].op == OP_PHI; k++) {
      u32 v = F->blk.p[h].ins.p[k];
      VecU l = {0};
      for (u32 j = 0; j < out.n; j++) {
        u32 x = F->pool.p[phi_find(F->ins.p + v, out.p[j])];
        vpush(l, out.p[j]), vpush(l, x);
      }
      u32 list = ir_list(F, l.p, l.n);
      u32 x = new_ins((Ins){.op = OP_PHI, .ty = F->ins.p[v].ty, .ct = F->ins.p[v].ct, .list = list, .nlist = l.n}, p);
      vpush(F->blk.p[p].ins, x), phi_add(v, p, x), free(l.p);
    }
    for (u32 j = 0; j < out.n; j++) phi_drop(h, out.p[j]), retarget(out.p[j], h, p);
    u32 j = new_ins((Ins){.op = OP_JMP, .t = {h}}, p);
    vpush(F->blk.p[p].ins, j), ir_preds(F);
  }
  free(out.p);
  return p;
}

static bool in_loop(const Loop *l, u32 b) {
  for (u32 k = 0; k < l->blk.n; k++) if (l->blk.p[k] == b) return true;
  return false;
}

static void hoist(void) {
  Loops ls = {0};
  find_loops(&ls), fwd_reset(), find_homes();
  u32 room = F->blk.n + ls.n, *in = xalloc(NULL, room * sizeof *in);
  for (u32 k = ls.n; k-- > 0;) {
    Loop *l = ls.p + k;
    for (u32 b = 0; b < room; b++) in[b] = NONE;
    for (u32 j = 0; j < l->blk.n; j++) in[l->blk.p[j]] = k;
    bool writes = false;
    for (u32 j = 0; j < l->blk.n; j++) for (u32 q = 0; q < F->blk.p[l->blk.p[j]].ins.n; q++) {
      const Ins *i = F->ins.p + F->blk.p[l->blk.p[j]].ins.p[q];
      writes |= op_has_effect(i) && !op_is_term(i->op);
    }
    VecU moved = {0};
    for (bool again = true; again;) {
      again = false;
      for (u32 j = 0; j < l->blk.n; j++) {
        VecU *il = &F->blk.p[l->blk.p[j]].ins;
        u32 b = l->blk.p[j], n = 0;
        for (u32 q = 0; q < il->n; q++) {
          u32 v = il->p[q];
          Ins *i = F->ins.p + v;
          bool ok = speculable(i) || (i->op == OP_LOAD && !writes && b == l->head && !(i->flags & IF_VOLATILE));
          if (ok) for (u32 c = uses(i), z = 0; z < c; z++) ok &= Home[*Use[z]] == NONE || in[Home[*Use[z]]] != k;
          if (!ok) { il->p[n++] = v; continue; }
          Home[v] = NONE, vpush(moved, v), again = true;
        }
        il->n = n;
      }
    }
    if (moved.n) {
      u32 pre = preheader(l->head, in, k);
      if (pre == NONE) die("internal: loop without entry");
      for (u32 up = l->parent; up != NONE; up = ls.p[up].parent) if (!in_loop(ls.p + up, pre)) vpush(ls.p[up].blk, pre);
      for (u32 q = 0; q < moved.n; q++) insert_before_term(pre, moved.p[q]);
    }
    free(moved.p);
  }
  free(in), loops_free(&ls), ir_preds(F);
}

static u32 mapped(const VecU *map, u32 v) {
  for (u32 q = 0; q < map->n; q += 2) if (map->p[q] == v) return map->p[q + 1];
  return v;
}

static void copy_tail(u32 from, u32 h, VecU *map) {
  VecU body = {0}, out = {0};
  const u32 *s;
  for (u32 k = 0; k < F->blk.p[h].ins.n; k++) vpush(body, F->blk.p[h].ins.p[k]);
  for (u32 n = ir_succ(F, h, &s), k = 0; k < n; k++) vpush(out, s[k]);
  VecU *l = &F->blk.p[from].ins;
  F->ins.p[l->p[--l->n]].op = OP_NOP;
  map->n = 0;
  for (u32 k = 0; k < body.n; k++) {
    Ins i = F->ins.p[body.p[k]];
    if (i.op == OP_PHI) {
      u32 x = F->pool.p[phi_find(&i, from)];
      for (u32 j = 0; j < body.n; j++) if (body.p[j] == x) {
        x = new_ins((Ins){.op = OP_COPY, .ty = i.ty, .ct = i.ct, .a = x}, from);
        vpush(F->blk.p[from].ins, x);
        break;
      }
      vpush(*map, body.p[k]), vpush(*map, x);
      continue;
    }
    u32 at = F->pool.n;
    for (u32 j = 0; j < i.nlist; j++) { u32 x = F->pool.p[i.list + j]; vpush(F->pool, x); }
    i.list = at;
    u32 v = new_ins(i, from);
    for (u32 n = uses(F->ins.p + v), j = 0; j < n; j++) *Use[j] = mapped(map, *Use[j]);
    vpush(F->blk.p[from].ins, v), vpush(*map, body.p[k]), vpush(*map, v);
  }
  phi_drop(h, from);
  for (u32 k = 0; k < out.n; k++) {
    bool seen = false;
    for (u32 j = 0; j < k; j++) seen |= out.p[j] == out.p[k];
    VecU *ol = &F->blk.p[out.p[k]].ins;
    for (u32 j = 0; !seen && j < ol->n && F->ins.p[ol->p[j]].op == OP_PHI; j++)
      phi_add(ol->p[j], from, mapped(map, F->pool.p[phi_find(F->ins.p + ol->p[j], h)]));
  }
  free(body.p), free(out.p);
}

static bool rotates(const Loop *l) {
  u32 h = l->head;
  const Ins *t = F->ins.p + term_of(h);
  if (t->op != OP_BR || l->blk.n < 2 || F->blk.p[h].ins.n > 14 || t->t[0] == h || t->t[1] == h) return false;
  if (in_loop(l, t->t[0]) == in_loop(l, t->t[1])) return false;
  for (u32 j = 0; j < F->blk.p[h].ins.n; j++) {
    const Ins *i = F->ins.p + F->blk.p[h].ins.p[j];
    if (is_call(i) || i->op == OP_NATIVE || i->op == OP_MCOPY || i->op == OP_MSET) return false;
  }
  return true;
}

static void rotate_loops(void) {
  Loops ls = {0};
  find_loops(&ls), fwd_reset(), find_homes();
  VecU heads = {0};
  for (u32 k = 0; k < ls.n; k++) vpush(heads, ls.p[k].head);
  for (u32 z = heads.n; z-- > 0;) {
    u32 h = heads.p[z], k = 0;
    loops_free(&ls), find_loops(&ls);
    while (k < ls.n && ls.p[k].head != h) k++;
    if (k == ls.n || !rotates(ls.p + k)) continue;
    VecU latch = {0}, all = {0}, map = {0}, defs = {0}, at = {0};
    for (u32 j = 0; j < F->blk.p[h].pred.n; j++) if (in_loop(ls.p + k, F->blk.p[h].pred.p[j])) vpush(latch, F->blk.p[h].pred.p[j]);
    u32 w = latch.n + 1;
    if (latch.n <= 3) {
      for (u32 j = 0; j < F->blk.p[h].ins.n; j++) if (F->ins.p[F->blk.p[h].ins.p[j]].ty) vpush(all, F->blk.p[h].ins.p[j]);
      for (u32 j = 0; j < all.n * w; j++) vpush(defs, all.p[j / w]);
      vpush(at, h);
      for (u32 q = 0; q < latch.n; q++) {
        u32 from = latch.p[q];
        if (F->ins.p[term_of(from)].op != OP_JMP) from = opt_edge(F, from, h);
        fwd_grow(), copy_tail(from, h, &map), vpush(at, from);
        for (u32 j = 0; j < all.n; j++) defs.p[j * w + q + 1] = mapped(&map, all.p[j]);
      }
      ir_preds(F);
      for (u32 j = 0; j < all.n; j++) ssa_fix(all.p[j], at.p, defs.p + j * w, w, true);
      commit(), simplify_phis();
    }
    free(latch.p), free(all.p), free(map.p), free(defs.p), free(at.p);
  }
  loops_free(&ls), free(heads.p);
}

static void enter(Module *m, Fn *f) { M = m, F = f, Fresh.n = 0, fwd_reset(); }

void opt_repair(Module *m, Fn *f, u32 value, const u32 *block, const u32 *def, u32 n) {
  enter(m, f), ir_preds(F);
  ssa_fix(value, block, def, n, false), commit(), simplify_phis();
}

void opt_loops(Module *m, Fn *f, Loops *out) { enter(m, f), find_loops(out); }

void opt_split(Module *m, Fn *f) {
  enter(m, f), ir_preds(F);
  for (u32 b = 0, n = F->blk.n; b < n; b++) {
    const u32 *s;
    VecU out = {0};
    for (u32 c = ir_succ(F, b, &s), k = 0; k < c; k++) {
      bool seen = false;
      for (u32 j = 0; j < out.n; j++) seen |= out.p[j] == s[k];
      if (!seen) vpush(out, s[k]);
    }
    if (out.n > 1) for (u32 k = 0; k < out.n; k++) if (F->blk.p[out.p[k]].pred.n > 1) opt_edge(F, b, out.p[k]);
    free(out.p);
  }
  ir_preds(F);
}

void opt_clean(Module *m, Fn *f) {
  enter(m, f);
  number_values(), drop_dead(), clean_cfg();
}

static void refresh_loops(void) {
  Loops ls = {0};
  find_loops(&ls), loops_free(&ls);
}

void opt_run(Module *m, Fn *f) {
  enter(m, f), clean_cfg();
  for (u32 k = 0; k < 3; k++) {
    fwd_reset(), split_slots();
    number_values(), drop_stores(), drop_dead(), clean_cfg();
    if (k == 1) merge_arms(), rotate_loops(), clean_cfg();
    if (k == 2) hoist();
  }
  for (u32 k = 0; k < 2; k++) number_values(), drop_dead(), clean_cfg();
  refresh_loops();
  Buf why = {0};
  if (!ir_verify(m, f, &why)) die("internal: after optimising %s", why.p);
  free(why.p);
}

u32 opt_cost(const Fn *f) {
  u32 n = 0;
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
    u8 op = f->ins.p[f->blk.p[b].ins.p[k]].op;
    n += op != OP_CONST && op != OP_PARAM && op != OP_ADDR && op != OP_SLOT && op != OP_PHI && op != OP_TRUNC;
  }
  return n;
}

static void paste(u32 b, u32 k, Fn *g) {
  u32 cv = F->blk.p[b].ins.p[k], base = F->blk.n, rest = base + g->blk.n, cases = F->cases.n;
  Ins call = F->ins.p[cv];
  const Sig *sig = M->sig.p + g->sig;
  u32 *map = xalloc(NULL, g->ins.n * sizeof *map);
  memset(map, 0, g->ins.n * sizeof *map);
  for (u32 j = 0; j <= g->blk.n; j++) vpush(F->blk, ((Block){.loop = NONE}));
  for (u32 j = 0; j < g->cases.n; j++) vpush(F->cases, g->cases.p[j]);
  VecU *l = &F->blk.p[b].ins, *r = &F->blk.p[rest].ins, head = {0}, rets = {0}, out = {0};
  const u32 *s;
  for (u32 j = k + 1; j < l->n; j++) vpush(*r, l->p[j]);
  l->n = k;
  for (u32 n = ir_succ(F, rest, &s), j = 0; j < n; j++) vpush(out, s[j]);
  for (u32 j = 0; j < out.n; j++) phi_rename(out.p[j], b, rest);
  for (u32 q = 0; q < g->blk.n; q++) for (u32 j = 0; j < g->blk.p[q].ins.n; j++) {
    u32 v = g->blk.p[q].ins.p[j];
    Ins i = g->ins.p[v];
    if (i.op == OP_PARAM) {
      map[v] = F->pool.p[call.list + (u32)i.imm];
      if (!sig->arg[i.imm].agg) continue;
      const Ctype *c = M->ct.p + sig->arg[i.imm].ct;
      u32 to = ir_new(F, (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = c->size, .align = c->align});
      u32 mv = ir_new(F, (Ins){.op = OP_MCOPY, .a = to, .b = map[v], .imm = c->size, .align = c->align});
      vpush(head, to), vpush(F->blk.p[b].ins, mv), map[v] = to;
      continue;
    }
    u32 at = F->pool.n;
    for (u32 e = 0; e < i.nlist; e++) vpush(F->pool, g->pool.p[i.list + e]);
    i.list = at, map[v] = ir_new(F, i);
    if (i.op == OP_SLOT) vpush(head, map[v]);
    else vpush(F->blk.p[base + q].ins, map[v]);
  }
  for (u32 q = 0; q < g->blk.n; q++) for (u32 j = 0; j < F->blk.p[base + q].ins.n; j++) {
    Ins *i = F->ins.p + F->blk.p[base + q].ins.p[j];
    for (u32 n = uses(i), e = 0; e < n; e++) *Use[e] = map[*Use[e]];
    if (i->op == OP_PHI) for (u32 e = 0; e < i->nlist; e += 2) F->pool.p[i->list + e] += base;
    if (i->op == OP_JMP || i->op == OP_BR || i->op == OP_SWITCH) i->t[0] += base;
    if (i->op == OP_BR) i->t[1] += base;
    if (i->op == OP_SWITCH) for (u32 e = 0; e < i->nlist; e += 2) F->pool.p[i->list + e] += cases, F->pool.p[i->list + e + 1] += base;
    if (i->op != OP_RET) continue;
    u32 v = i->a;
    i->op = OP_JMP, i->a = 0, i->t[0] = rest;
    vpush(rets, base + q), vpush(rets, v);
    if (!sig->ret.agg) continue;
    const Ctype *c = M->ct.p + sig->ret.ct;
    u32 mv = ir_new(F, (Ins){.op = OP_MCOPY, .a = call.c, .b = v, .imm = c->size, .align = c->align});
    VecU *bl = &F->blk.p[base + q].ins;
    u32 t = bl->p[bl->n - 1];
    bl->p[bl->n - 1] = mv, vpush(*bl, t), j++;
  }
  u32 go = ir_new(F, (Ins){.op = OP_JMP, .t = {base}});
  vpush(F->blk.p[b].ins, go), fwd_grow();
  F->ins.p[cv].op = OP_NOP;
  if (call.ty && rets.n) {
    u32 list = ir_list(F, rets.p, rets.n);
    F->ins.p[cv] = (Ins){.op = OP_PHI, .ty = call.ty, .ct = call.ct, .list = list, .nlist = rets.n};
    insert_front(rest, cv);
  } else if (call.ty) {
    u32 x = new_undef(call.ty, call.ct);
    F->ins.p[cv].ty = T_VOID, Fwd[cv] = x;
  }
  for (u32 e = 0; e < head.n; e++) vpush(Fresh, head.p[e]);
  commit(), clean_cfg();
  free(map), free(head.p), free(rets.p), free(out.p);
}

static u64 slot_bytes(const Fn *g) {
  u64 n = 0;
  for (u32 k = 0; k < g->blk.p[0].ins.n; k++) if (g->ins.p[g->blk.p[0].ins.p[k]].op == OP_SLOT) n += g->ins.p[g->blk.p[0].ins.p[k]].imm;
  return n;
}

static bool is_leaf(const Fn *g) {
  for (u32 q = 0; q < g->blk.n; q++) for (u32 j = 0; j < g->blk.p[q].ins.n; j++) if (is_call(g->ins.p + g->blk.p[q].ins.p[j])) return false;
  return true;
}

static u8 *Seen;

static bool absorbs(const Module *m, const Fn *f, u32 b, const Ins *i) {
  if (i->op != OP_CALL || m->sym.p[i->sym].fn == NONE) return false;
  u32 at = m->sym.p[i->sym].fn;
  const Fn *g = m->fn.p + at;
  const Sig *s = m->sig.p + g->sig;
  if (Seen[at] != 2 || g->level != f->level || s->variadic || s->narg != i->nlist || slot_bytes(g) > 8192) return false;
  if (i->ty && !s->ret.agg && i->ty != s->ret.ty) return false;
  u32 cost = opt_cost(g);
  return cost <= 30 || (is_leaf(g) && cost <= (f->blk.p[b].depth ? 260 : 60));
}

static void inline_into(Module *m, u32 at) {
  Fn *f = m->fn.p + at;
  Seen[at] = 1;
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
    const Ins *i = f->ins.p + f->blk.p[b].ins.p[k];
    if (i->op != OP_CALL || m->sym.p[i->sym].fn == NONE) continue;
    u32 g = m->sym.p[i->sym].fn;
    if (!Seen[g] && m->fn.p[g].level != L_NONE) inline_into(m, g);
  }
  bool any = false;
  for (bool again = true; again && opt_cost(f) < 6000;) {
    again = false, enter(m, f);
    for (u32 b = 0; b < f->blk.n && !again; b++) for (u32 k = 0; k < f->blk.p[b].ins.n && !again; k++) {
      const Ins *i = f->ins.p + f->blk.p[b].ins.p[k];
      if (!absorbs(m, f, b, i)) continue;
      paste(b, k, m->fn.p + m->sym.p[i->sym].fn), refresh_loops(), again = any = true;
    }
  }
  if (any) opt_run(m, f);
  Seen[at] = 2;
}

void opt_inline(Module *m) {
  Seen = xalloc(Seen, m->fn.n + 1), memset(Seen, 0, m->fn.n + 1);
  for (u32 k = 0; k < m->fn.n; k++) if (!Seen[k] && m->fn.p[k].level != L_NONE) inline_into(m, k);
}
