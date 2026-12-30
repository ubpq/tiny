#include "ir.h"

const char *const op_name[OP_COUNT] = {
#define X(n) #n,
  IR_OPS(X)
#undef X
};
const char *const ty_name[10] = {"void", "i8", "i16", "i32", "i64", "i128", "f32", "f64", "ptr", "nat"};

u32 ty_size(const Module *m, const Ins *i) {
  static const u8 size[] = {0, 1, 2, 4, 8, 16, 4, 8, 8};
  return i->ty == T_NAT ? m->ct.p[i->ct].size : size[i->ty];
}

bool op_is_term(u8 op) { return op >= OP_JMP; }

bool op_has_effect(const Ins *i) {
  switch (i->op) {
  case OP_STORE: case OP_MCOPY: case OP_MSET: case OP_CALL: case OP_ICALL: return true;
  case OP_NATIVE: return !(i->flags & (IF_PURE | IF_READS));
  case OP_LOAD: return i->flags & IF_VOLATILE;
  default: return op_is_term(i->op);
  }
}

u32 ir_new(Fn *f, Ins i) {
  if (!f->ins.n) vpush(f->ins, (Ins){0});
  vpush(f->ins, i);
  return f->ins.n - 1;
}

u32 ir_add(Fn *f, u32 block, Ins i) {
  u32 v = ir_new(f, i);
  vpush(f->blk.p[block].ins, v);
  return v;
}

u32 ir_list(Fn *f, const u32 *v, u32 n) {
  u32 at = f->pool.n;
  for (u32 i = 0; i < n; i++) vpush(f->pool, v[i]);
  return at;
}

u32 ir_uses(Fn *f, Ins *i, u32 **out, u32 max) {
  u32 n = 0;
#define USE(x) do { if (n < max) out[n] = &(x); n++; } while (0)
  if (i->a) USE(i->a);
  if (i->b) USE(i->b);
  if (i->c) USE(i->c);
  u32 step = i->op == OP_PHI ? 2 : 1;
  if (i->op != OP_SWITCH)
    for (u32 k = step - 1; k < i->nlist; k += step) USE(f->pool.p[i->list + k]);
#undef USE
  return n;
}

u32 ir_succ(const Fn *f, u32 block, const u32 **out) {
  static _Thread_local VecU s;
  const Block *b = f->blk.p + block;
  s.n = 0, vgrow(s, 1);
  if (b->ins.n) {
    const Ins *i = f->ins.p + b->ins.p[b->ins.n - 1];
    if (i->op == OP_JMP || i->op == OP_BR || i->op == OP_SWITCH) vpush(s, i->t[0]);
    if (i->op == OP_BR) vpush(s, i->t[1]);
    if (i->op == OP_SWITCH) for (u32 k = 1; k < i->nlist; k += 2) vpush(s, f->pool.p[i->list + k]);
  }
  *out = s.p;
  return s.n;
}

void ir_preds(Fn *f) {
  const u32 *s;
  for (u32 b = 0; b < f->blk.n; b++) f->blk.p[b].pred.n = 0;
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 n = ir_succ(f, b, &s), k = 0; k < n; k++) {
      VecU *p = &f->blk.p[s[k]].pred;
      u32 j = 0;
      while (j < p->n && p->p[j] != b) j++;
      if (j == p->n) vpush(*p, b);
    }
}

static void dump_ins(const Module *m, Fn *f, u32 v, Buf *o) {
  const Ins *i = f->ins.p + v;
  bputs(o, "  ");
  if (i->ty) bprintf(o, "%%%u = ", v);
  bprintf(o, "%s", op_name[i->op]);
  if (i->ty) bprintf(o, ".%s", i->ty == T_NAT ? m->ct.p[i->ct].name : ty_name[i->ty]);
  if (i->a) bprintf(o, " %%%u", i->a);
  if (i->b) bprintf(o, " %%%u", i->b);
  if (i->c) bprintf(o, " %%%u", i->c);
  if (i->op == OP_CONST || i->op == OP_PARAM || i->op == OP_SLOT || i->op == OP_ADDR || i->op == OP_MCOPY || i->op == OP_MSET)
    bprintf(o, " #%#llx", (unsigned long long)i->imm);
  if (i->hi) bprintf(o, ":%#llx", (unsigned long long)i->hi);
  if (i->op == OP_ADDR || i->op == OP_CALL) bprintf(o, " @%s", m->sym.p[i->sym].name ? m->sym.p[i->sym].name : "<str>");
  if (i->text) bprintf(o, " `%s`", i->text);
  if (i->op == OP_SWITCH) {
    for (u32 k = 0; k < i->nlist; k += 2)
      bprintf(o, " %llu:b%u", (unsigned long long)f->cases.p[f->pool.p[i->list + k]], f->pool.p[i->list + k + 1]);
  } else if (i->op == OP_PHI) {
    for (u32 k = 0; k < i->nlist; k += 2) bprintf(o, " b%u:%%%u", f->pool.p[i->list + k], f->pool.p[i->list + k + 1]);
  } else for (u32 k = 0; k < i->nlist; k++) bprintf(o, "%s%%%u", k ? ", " : " (", f->pool.p[i->list + k]);
  if (i->nlist && i->op != OP_SWITCH && i->op != OP_PHI) bputs(o, ")");
  if (i->op == OP_JMP || i->op == OP_BR || i->op == OP_SWITCH) bprintf(o, " b%u", i->t[0]);
  if (i->op == OP_BR) bprintf(o, " b%u", i->t[1]);
  if (i->align) bprintf(o, " align %u", i->align);
  if (i->flags) bprintf(o, " !%u", i->flags);
  bputs(o, "\n");
}

void ir_dump(const Module *m, Fn *f, Buf *o) {
  bprintf(o, "fn %s level %d\n", f->name, f->level);
  for (u32 b = 0; b < f->blk.n; b++) {
    bprintf(o, "b%u:%s\n", b, f->blk.p[b].hot ? " hot" : "");
    for (u32 k = 0; k < f->blk.p[b].ins.n; k++) dump_ins(m, f, f->blk.p[b].ins.p[k], o);
  }
}

bool ir_verify(const Module *m, Fn *f, Buf *why) {
  u32 ok = why->n, *home = xalloc(NULL, (f->ins.n + 1) * sizeof *home);
#define BAD(...) (bprintf(why, "%s: b%u: ", f->name, b), bprintf(why, __VA_ARGS__), bputs(why, "\n"))
  for (u32 i = 0; i < f->ins.n; i++) home[i] = NONE;
  ir_preds(f);
  for (u32 b = 0; b < f->blk.n; b++) {
    VecU *l = &f->blk.p[b].ins;
    bool body = false;
    if (!l->n || !op_is_term(f->ins.p[l->p[l->n - 1]].op)) BAD("no terminator");
    for (u32 k = 0; k < l->n; k++) {
      Ins *i = f->ins.p + l->p[k];
      if (home[l->p[k]] != NONE) BAD("%%%u placed twice", l->p[k]);
      home[l->p[k]] = b;
      if (op_is_term(i->op) && k + 1 < l->n) BAD("terminator %%%u inside the block", l->p[k]);
      if (i->op != OP_PHI) body = true;
      else if (body) BAD("late PHI %%%u", l->p[k]);
      if (i->op == OP_SLOT && b) BAD("SLOT outside the entry block");
      if (i->op == OP_PHI && i->nlist != 2 * f->blk.p[b].pred.n)
        BAD("PHI %%%u has %u inputs for %u predecessors", l->p[k], i->nlist / 2, f->blk.p[b].pred.n);
      if (i->ty == T_NAT && i->ct >= m->ct.n) BAD("%%%u has no C type", l->p[k]);
      if (i->ty == T_NAT && i->op >= OP_ADD && i->op <= OP_I2P && i->op != OP_SELECT && i->op != OP_BITCAST)
        BAD("%%%u: arithmetic on a native type", l->p[k]);
    }
    const u32 *s;
    for (u32 n = ir_succ(f, b, &s), k = 0; k < n; k++) if (!s[k] || s[k] >= f->blk.n) BAD("bad successor b%u", s[k]);
  }
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
      u32 v = f->blk.p[b].ins.p[k], *use[64], n = ir_uses(f, f->ins.p + v, use, 64);
      for (u32 j = 0; j < MIN(n, 64); j++)
        if (*use[j] >= f->ins.n || home[*use[j]] == NONE) BAD("%%%u uses unplaced %%%u", v, *use[j]);
        else if (!f->ins.p[*use[j]].ty) BAD("%%%u uses void %%%u", v, *use[j]);
    }
#undef BAD
  free(home);
  return why->n == ok;
}
