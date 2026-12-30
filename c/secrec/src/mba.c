#include "guard.h"
#include "hard.h"

typedef u32 N;
enum { N_CONST, N_VAR, N_KEY, N_ADD, N_SUB, N_MUL, N_AND, N_OR, N_XOR, N_NOT, N_NEG };
typedef struct {
  u8 op;
  N a, b;
  u64 k, val;
  const char *text;
  u32 ref;
} Node;

typedef enum { KEY_INVERSE, KEY_LINEAR, KEY_XOR } KeyRel;
typedef struct { KeyRel rel; u32 a, b, c; u64 p, q, r; } Relation;
typedef struct { const char *name; u64 val[2]; } Cell;
typedef struct { const char *name; u64 value; } Watch;
static struct { Module *m; Vec(Cell) cell; Vec(Relation) rel; u32 cells, rels; Watch watch[3]; const char *check; } keys;

static struct { Vec(Node) n; Rng *r; bool keyed, base; N live[8]; u32 nlive, hidden; } g;

static u64 odd_inverse(u64 a) {
  u64 x = a;
  for (int i = 0; i < 5; i++) x *= 2 - a * x;
  return x;
}

static N node(u8 op, N a, N b, u64 k, const char *text) {
  vpush(g.n, ((Node){op, a, b, k, 0, text, 0}));
  return g.n.n - 1;
}

static N num(u64 k) { return node(N_CONST, 0, 0, k, NULL); }

static u64 eval1(u8 op, u64 a, u64 b) {
  switch (op) {
  case N_ADD: return a + b;
  case N_SUB: return a - b;
  case N_MUL: return a * b;
  case N_AND: return a & b;
  case N_OR: return a | b;
  case N_XOR: return a ^ b;
  case N_NOT: return ~a;
  default: return -a;
  }
}

static N mk(u8 op, N a, N b) {
  const Node *x = g.n.p + a, *y = g.n.p + b;
  bool kx = x->op == N_CONST, ky = y->op == N_CONST, unary = op >= N_NOT;
  if (kx && (unary || ky)) return num(eval1(op, x->k, y->k));
  if (ky && !y->k && (op == N_ADD || op == N_SUB || op == N_OR || op == N_XOR)) return a;
  if (kx && !x->k && (op == N_ADD || op == N_OR || op == N_XOR)) return b;
  if (op == N_MUL && ((kx && !x->k) || (ky && !y->k))) return num(0);
  if (op == N_MUL && ky && y->k == 1) return a;
  if (op == N_MUL && kx && x->k == 1) return b;
  if (op == N_NOT && x->op == N_NOT) return x->a;
  if (a == b && (op == N_AND || op == N_OR)) return a;
  return node(op, a, b, 0, NULL);
}

static u64 bits(void) {
  u64 v = rng(g.r);
  return rng_below(g.r, 3) ? v : (u64)((i64)v >> (32 + rng_below(g.r, 28)));
}

static u32 cell(u64 v0, u64 v1) {
  vpush(keys.cell, ((Cell){hard_ident(keys.m), {v0, v1}}));
  return keys.cell.n - 1;
}

static void shuffle(Rng *r, u32 *v, u32 n) {
  for (u32 i = n; i > 1; i--) {
    u32 j = rng_below(r, i), t = v[i - 1];
    v[i - 1] = v[j], v[j] = t;
  }
}

static const char *keys_check(Module *m, Rng *r) {
  Buf *h = &m->head;
  const char *stop = guard_stop(m), *fn = hard_ident(m), *x = hard_ident(m), *t = hard_ident(m);
  for (u32 i = 0; i < LEN(keys.watch); i++) keys.watch[i].name = guard_key(m, &keys.watch[i].value);
  bprintf(h, "static __attribute__((noinline)) void %s(unsigned long) %s;\nstatic void %s(unsigned long %s) {\n  unsigned long %s = 0;\n",
          fn, hard_label(m, fn), fn, x, t);
  u64 v = 0;
  for (u32 i = 0; i < LEN(keys.watch); i++) {
    u64 k = rng(r) | 1;
    u32 s = 27 + rng_below(r, 9);
    bprintf(h, "  %s = (%s ^ %s(%s)) * %lluul, %s ^= %s >> %u;\n", t, t, keys.watch[i].name, x, (unsigned long long)k, t, t, s);
    v = (v ^ keys.watch[i].value) * k, v ^= v >> s;
  }
  bprintf(h, "  if (%s != %lluul) %s();\n}\n", t, (unsigned long long)v, stop);
  return fn;
}

static void keys_group(Rng *r, Buf *code, const char *s, const char *x, u32 pairs, u32 nrel, bool watched) {
  u32 first = keys.cell.n, s1 = 23 + rng_below(r, 14), s2 = 23 + rng_below(r, 14);
  u64 m1 = rng(r) | 1, m2 = rng(r) | 1;
  for (u32 i = 0; i < pairs; i++) {
    u64 a = rng(r) | 1, b = rng(r) | 1, k = rng(r) | 1;
    u32 p = cell(a, b), q = cell(odd_inverse(a), odd_inverse(b));
    const Watch *w = keys.watch + rng_below(r, LEN(keys.watch));
    bprintf(code, "  %s = (%s ^ %s >> %u) * %lluul, %s = (%s ^ %s >> %u) * %lluul;\n", s, s, s, s1, (unsigned long long)m1, s, s, s, s2,
            (unsigned long long)m2);
    bprintf(code, "  %s = %s = (%s ^ %s >> 32) | 1;\n", keys.cell.p[p].name, x, s, s);
    for (u32 j = 0; j < 5; j++) bprintf(code, "  %s *= 2 - %s * %s;\n", x, keys.cell.p[p].name, x);
    if (watched)
      bprintf(code, "  %s = %s + %s(%s) * %lluul + %lluul;\n", keys.cell.p[q].name, x, w->name, s, (unsigned long long)k,
              (unsigned long long)-(w->value * k));
    else bprintf(code, "  %s = %s;\n", keys.cell.p[q].name, x);
    vpush(keys.rel, ((Relation){KEY_INVERSE, p, q, 0, 0, 0, 0}));
  }
  for (u32 i = 0; i < nrel; i++) {
    u32 n = keys.cell.n - first, a = rng_below(r, n), b = first + (a + 1 + rng_below(r, n - 1)) % n;
    const Cell ca = keys.cell.p[a += first], cb = keys.cell.p[b];
    const Watch *w = keys.watch + rng_below(r, LEN(keys.watch));
    Relation e = {i & 1 ? KEY_XOR : KEY_LINEAR, a, b, 0, rng(r) | 1, rng(r) | 1, rng(r)};
    u64 v[2], k = rng(r) | 1, rest = !watched ? e.r : e.rel == KEY_LINEAR ? e.r - w->value * k : e.r ^ w->value * k;
    for (int j = 0; j < 2; j++)
      v[j] = e.rel == KEY_LINEAR ? e.p * ca.val[j] + e.q * cb.val[j] + e.r : ca.val[j] ^ (cb.val[j] * e.q) ^ e.r;
    e.c = cell(v[0], v[1]);
    const char *live = watched ? xfmt("%s(%s) * %lluul", w->name, s, (unsigned long long)k) : "0";
    if (e.rel == KEY_LINEAR)
      bprintf(code, "  %s = %s * %lluul + %s * %lluul + %lluul + %s;\n", keys.cell.p[e.c].name, ca.name, (unsigned long long)e.p, cb.name,
              (unsigned long long)e.q, (unsigned long long)rest, live);
    else
      bprintf(code, "  %s = %s ^ %s * %lluul ^ %lluul ^ %s;\n", keys.cell.p[e.c].name, ca.name, cb.name, (unsigned long long)e.q,
              (unsigned long long)rest, live);
    vpush(keys.rel, e);
  }
}

static void keys_open(Module *m) {
  if (keys.m == m) return;
  keys.m = m, keys.cell.n = keys.rel.n = 0;
  Rng r;
  rng_seed(&r, m->opt.seed, "keys");
  Buf *h = &m->head, code = {0};
  u32 order[48];
  const char *s = hard_ident(m), *fn = hard_ident(m), *x = hard_ident(m);
  keys.check = keys_check(m, &r);
  keys_group(&r, &code, s, x, 1, 3, false);
  keys.cells = keys.cell.n, keys.rels = keys.rel.n;
  bprintf(&code, "  %s(%s);\n", keys.check, s);
  keys_group(&r, &code, s, x, 2 + rng_below(&r, 2), 5 + rng_below(&r, 4), true);
  u32 n = MIN(keys.cell.n, LEN(order));
  for (u32 i = 0; i < n; i++) order[i] = i;
  shuffle(&r, order, n);
  for (u32 i = 0; i < n; i++) {
    const char *c = keys.cell.p[order[i]].name;
    bprintf(h, "static unsigned long %s %s = %lluul;\n", c, hard_label(m, c), (unsigned long long)rng(&r));
  }
  irc_ctor(h, fn, hard_label(m, fn));
  bprintf(h, "  unsigned long %s, %s = (unsigned long)&%s ^ (unsigned long)&%s * %lluul;\n%.*s}\n",
          x, s, x, fn, (unsigned long long)(rng(&r) | 1), (int)code.n, code.p);
  free(code.p);
}

void hard_open(Module *m) { keys_open(m); }

const char *hard_watch(Module *m, Rng *r, u64 *value) {
  keys_open(m);
  const Watch *w = keys.watch + rng_below(r, LEN(keys.watch));
  return *value = w->value, w->name;
}

const char *hard_check(Module *m) { return keys_open(m), keys.check; }

void hard_pair(Module *m, Rng *r, const char **factor, const char **inverse, const char **other) {
  keys_open(m);
  const Relation *e;
  do e = keys.rel.p + keys.rels + rng_below(r, keys.rel.n - keys.rels); while (e->rel != KEY_INVERSE);
  bool swap = rng_below(r, 2);
  *factor = keys.cell.p[swap ? e->b : e->a].name, *inverse = keys.cell.p[swap ? e->a : e->b].name;
  do *other = keys.cell.p[keys.cells + rng_below(r, keys.cell.n - keys.cells)].name; while (*other == *factor || *other == *inverse);
}

static N key(u32 c) { return node(N_KEY, 0, 0, c, keys.cell.p[c].name); }

static N hidden(u64 v) {
  const Relation *e = keys.rel.p + (g.base ? rng_below(g.r, keys.rels) : keys.rels + rng_below(g.r, keys.rel.n - keys.rels));
  N a = key(e->a), b = key(e->b);
  if (e->rel == KEY_INVERSE) {
    u64 k = rng(g.r) | 1;
    if (v & 1) return mk(N_MUL, mk(N_MUL, a, num(v * odd_inverse(k))), mk(N_MUL, b, num(k)));
    return mk(N_ADD, mk(N_MUL, mk(N_MUL, a, num(k)), b), num(v - k));
  }
  N c = key(e->c);
  if (e->rel == KEY_LINEAR) {
    u64 k = rng(g.r) | 1;
    N s = mk(N_ADD, mk(N_MUL, a, num(k * e->p)), mk(N_MUL, b, num(k * e->q)));
    return mk(N_ADD, mk(N_SUB, mk(N_MUL, c, num(k)), s), num(v - k * e->r));
  }
  return mk(N_XOR, mk(N_XOR, c, mk(N_MUL, b, num(e->q))), mk(N_XOR, a, num(e->r ^ v)));
}

static N coef(u64 v) {
  if (!g.keyed || !g.hidden || rng_below(g.r, 2)) return num(v);
  g.hidden--;
  return hidden(v);
}

typedef struct { u32 table; N n; } Bitfn;

static Bitfn bitfn(const N *atom, u32 nv, u32 size) {
  if (size <= 1) {
    u32 v = rng_below(g.r, nv), t = 0;
    for (u32 i = 0; i < 1u << nv; i++) t |= (i >> v & 1) << i;
    return (Bitfn){t, atom[v]};
  }
  u32 k = 1 + rng_below(g.r, size - 1), full = (1u << (1u << nv)) - 1, op = rng_below(g.r, 6);
  Bitfn a = bitfn(atom, nv, k), b = bitfn(atom, nv, size - k);
  if (op == 3) a.table ^= full, a.n = mk(N_NOT, a.n, a.n);
  if (op == 4) b.table ^= full, b.n = mk(N_NOT, b.n, b.n);
  switch (op) {
  case 0: case 3: return (Bitfn){a.table & b.table, mk(N_AND, a.n, b.n)};
  case 1: case 4: return (Bitfn){a.table | b.table, mk(N_OR, a.n, b.n)};
  case 2: return (Bitfn){a.table ^ b.table, mk(N_XOR, a.n, b.n)};
  default: return (Bitfn){(a.table ^ b.table) ^ full, mk(N_NOT, mk(N_XOR, a.n, b.n), 0)};
  }
}

#define MAXT 12
typedef struct { u32 nv, m; Bitfn f[MAXT]; u64 c[MAXT], null[MAXT]; } Linear;

static bool solve(Linear *l, const u64 *target) {
  u32 rows = 1u << l->nv, pivot[8];
  u64 a[8][MAXT + 1];
  bool used[MAXT] = {0};
  for (u32 i = 0; i < rows; i++) {
    for (u32 j = 0; j < l->m; j++) a[i][j] = l->f[j].table >> i & 1;
    a[i][l->m] = target[i];
  }
  for (u32 i = 0; i < rows; i++) {
    u32 start = rng_below(g.r, l->m), p = NONE;
    for (u32 k = 0; k < l->m && p == NONE; k++) {
      u32 j = (start + k) % l->m;
      if (!used[j] && a[i][j] & 1) p = j;
    }
    if (p == NONE) return false;
    u64 inv = odd_inverse(a[i][p]);
    used[p] = true, pivot[i] = p;
    for (u32 j = 0; j <= l->m; j++) a[i][j] *= inv;
    for (u32 k = 0; k < rows; k++) {
      u64 q = a[k][p];
      if (k != i) for (u32 j = 0; j <= l->m; j++) a[k][j] -= q * a[i][j];
    }
  }
  for (u32 j = 0; j < l->m; j++) if (!used[j]) l->c[j] = bits(), l->null[j] = bits() | 1;
  for (u32 i = 0; i < rows; i++) {
    u64 c = a[i][l->m], n = 0;
    for (u32 j = 0; j < l->m; j++) if (!used[j]) c -= a[i][j] * l->c[j], n -= a[i][j] * l->null[j];
    l->c[pivot[i]] = c, l->null[pivot[i]] = n;
  }
  return true;
}

static N rewrite(u8 op, N a, N b, u32 depth);

static Bitfn distinct(const N *atom, u32 nv, const Bitfn *seen, u32 nseen) {
  u32 full = (1u << (1u << nv)) - 1, at = g.n.n;
  for (u32 tries = 0;; tries++) {
    g.n.n = at;
    Bitfn f = bitfn(atom, nv, 1 + rng_below(g.r, nv + 1));
    u32 k = 0;
    while (k < nseen && seen[k].table != f.table) k++;
    if (f.table && f.table != full && (k == nseen || tries > 200)) return f;
  }
}

static N linear_form(N x, N y) {
  N atom[2] = {x, y};
  Bitfn f = x == y ? (Bitfn){0, mk(N_XOR, x, num(bits()))} : distinct(atom, 2, (Bitfn[]){{10, 0}, {12, 0}}, 2);
  N s = mk(N_ADD, mk(N_MUL, x, num(bits() | 1)), mk(N_MUL, f.n, num(bits() | 1)));
  return mk(N_ADD, s, coef(bits()));
}

static N pick_live(N x, N y) {
  if (g.nlive && rng_below(g.r, 4)) return g.live[rng_below(g.r, g.nlive)];
  return rng_below(g.r, 2) ? x : y;
}

static void product_pair(N x, N y, N *one, N *two) {
  N u = linear_form(x, pick_live(x, y)), v = linear_form(y, pick_live(x, y));
  if (rng_below(g.r, 3)) {
    N p = mk(N_MUL, mk(N_AND, u, v), mk(N_OR, u, v));
    N nu = mk(N_NOT, u, 0), nv = mk(N_NOT, v, 0);
    N q = mk(N_MUL, mk(N_AND, u, nv), mk(N_AND, nu, v));
    *one = mk(N_MUL, u, v), *two = mk(N_ADD, p, q);
  } else {
    N w = mk(N_XOR, u, v), d = mk(N_AND, u, v);
    N s = mk(N_ADD, w, mk(N_ADD, d, d));
    *one = mk(N_MUL, s, mk(N_SUB, u, v));
    *two = mk(N_SUB, mk(N_MUL, u, u), mk(N_MUL, v, v));
  }
}

static N foreign(N a, N b) {
  N z = pick_live(a, b);
  u32 k = rng_below(g.r, g.keyed ? 4 : 3);
  if (k == 3) return mk(N_ADD, mk(N_MUL, z, key(keys.cells + rng_below(g.r, keys.cell.n - keys.cells))), num(bits()));
  if (k == 2) return mk(N_ADD, mk(N_MUL, mk(N_ADD, a, num(bits())), z), b);
  return mk(N_ADD, mk(N_MUL, z, num(bits() | 5)), num(bits()));
}

static N linear(u8 op, N a, N b, u32 depth) {
  bool unary = op >= N_NOT || a == b;
  Linear l = {.nv = !unary && rng_below(g.r, depth + 1) ? 3 : 2};
  N atom[3] = {a, unary ? foreign(a, a) : b, 0}, one, two, sum[2] = {0, 0};
  if (l.nv == 3) atom[2] = foreign(a, b);
  u32 rows = 1u << l.nv, order[MAXT], at = g.n.n;
  u64 target[8];
  for (u32 i = 0; i < rows; i++) {
    u64 x = i & 1, y = i >> 1 & 1;
    if (a == b) y = x;
    target[i] = op == N_NOT ? 1 - x : eval1(op, x, y);
  }
  do {
    g.n.n = at, l.m = rows + 1 + rng_below(g.r, 2);
    for (u32 j = 0; j < l.m; j++) l.f[j] = distinct(atom, l.nv, l.f, j);
  } while (!solve(&l, target));
  if (depth > 1) product_pair(a, b, &one, &two);
  else one = two = mk(N_MUL, linear_form(a, pick_live(a, b)), mk(N_XOR, pick_live(b, a), num(bits())));
  for (u32 j = 0; j < l.m; j++) order[j] = j;
  shuffle(g.r, order, l.m);
  for (u32 k = 0; k < l.m; k++) {
    u32 j = order[k];
    if (!(l.c[j] | l.null[j])) continue;
    N c = mk(N_ADD, coef(l.c[j]), mk(N_MUL, k & 1 ? one : two, num(l.null[j])));
    N t = mk(N_MUL, l.f[j].n, c);
    sum[k & 1] = sum[k & 1] ? mk(N_ADD, sum[k & 1], t) : t;
  }
  return depth > 1 && rng_below(g.r, 2) ? rewrite(N_ADD, sum[0], sum[1], depth - 1) : mk(N_ADD, sum[0], sum[1]);
}

static N wrapped(u8 op, N a, N b, u32 depth) {
  u64 p = rng(g.r) | 1, q = rng(g.r) << 32 | (u64)1 << 32, ip = odd_inverse(p);
  N e1 = rewrite(op, a, b, depth - 1), e2 = rewrite(op, a, b, depth - 1), e3 = rng_below(g.r, 2) ? mk(op, a, b) : e1;
  N w = mk(N_ADD, mk(N_MUL, e1, coef(p)), mk(N_MUL, mk(N_MUL, e2, num(q)), e3));
  return mk(N_MUL, w, mk(N_ADD, coef(ip), mk(N_MUL, w, num(-(ip * ip * ip * q)))));
}

static N product(N a, N b, u32 depth) {
  if (rng_below(g.r, 2)) {
    N p = mk(N_MUL, rewrite(N_AND, a, b, depth - 1), mk(N_OR, a, b));
    N q = mk(N_MUL, mk(N_AND, a, mk(N_NOT, b, 0)), mk(N_AND, mk(N_NOT, a, 0), b));
    return rewrite(N_ADD, p, q, depth - 1);
  }
  N s = pick_live(a, b), t = linear_form(b, pick_live(a, b));
  N u = rewrite(N_ADD, a, s, depth - 1), v = rewrite(N_SUB, b, t, depth - 1);
  N rest = mk(N_SUB, mk(N_MUL, u, t), mk(N_MUL, s, b));
  return mk(N_ADD, mk(N_MUL, u, v), rest);
}

static N rewrite(u8 op, N a, N b, u32 depth) {
  if (!depth) return mk(op, a, b);
  if (op == N_MUL) return product(a, b, depth);
  if (depth > 1 && !rng_below(g.r, 3)) return wrapped(op, a, b, depth);
  return linear(op, a, b, depth);
}

static void check(N root, u8 op, N x, N y, u64 constant) {
  static const u64 corner[] = {0, 1, ~0ull, 1ull << 63, 0x7fffffffffffffffull, 0xffffffffu, 0x80000000u, 2};
  for (u32 t = 0; t < 24; t++) {
    for (u32 i = 0; i < g.n.n; i++) {
      Node *n = g.n.p + i;
      if (n->op == N_CONST) n->val = n->k;
      else if (n->op == N_VAR) n->val = t < 12 ? corner[rng_below(g.r, 8)] : rng(g.r);
      else if (n->op == N_KEY) n->val = keys.cell.p[n->k].val[t & 1];
      else n->val = eval1(n->op, g.n.p[n->a].val, g.n.p[n->b].val);
    }
    if (g.n.p[root].val != (op == N_CONST ? constant : eval1(op, g.n.p[x].val, g.n.p[y].val)))
      die("internal: an MBA identity does not hold");
  }
}

static bool simple(const char *s) {
  for (; *s; s++) if (!(*s == '_' || (*s >= '0' && *s <= '9') || ((*s | 32) >= 'a' && (*s | 32) <= 'z'))) return false;
  return true;
}

static void show(N i, bool def, Buf *o) {
  static const char *const sign[] = {[N_ADD] = "+", [N_SUB] = "-", [N_MUL] = "*", [N_AND] = "&", [N_OR] = "|", [N_XOR] = "^"};
  const Node *n = g.n.p + i;
  if (n->op == N_CONST) bprintf(o, "%lluul", (unsigned long long)n->k);
  else if (!def && n->text) bprintf(o, simple(n->text) ? "%s" : "(%s)", n->text);
  else if (n->op == N_VAR) bputs(o, n->text);
  else if (n->op >= N_NOT) bputs(o, n->op == N_NOT ? "~" : "-"), show(n->a, false, o);
  else {
    if (!def) bputs(o, "(");
    show(n->a, false, o), bprintf(o, " %s ", sign[n->op]), show(n->b, false, o);
    if (!def) bputs(o, ")");
  }
}

static void emit(N root, Buf *o) {
  g.n.p[root].ref = 1;
  for (u32 i = root + 1; i--;) {
    const Node n = g.n.p[i];
    if (!n.ref || n.op <= N_KEY) continue;
    g.n.p[n.a].ref++;
    if (n.op < N_NOT) g.n.p[n.b].ref++;
  }
  bool open = false;
  for (u32 i = 1; i < root; i++) {
    Node *n = g.n.p + i;
    if (n->ref < 2 || n->op == N_CONST || (n->text && simple(n->text))) continue;
    const char *t = hard_ident(NULL);
    bprintf(o, "%sunsigned long %s = ", open ? "" : "({ ", t), show(i, true, o), bputs(o, "; ");
    n->text = t, open = true;
  }
  if (open) show(root, true, o), bputs(o, "; })");
  else show(root, false, o);
}

static void start(Module *m, Rng *r, u32 hide) {
  if (m) keys_open(m);
  g.n.n = 0, g.r = r, g.keyed = m, g.nlive = 0, g.hidden = hide;
  num(0);
}

static u8 from_ir(u8 op) {
  switch (op) {
  case OP_ADD: return N_ADD;
  case OP_SUB: return N_SUB;
  case OP_MUL: return N_MUL;
  case OP_AND: return N_AND;
  case OP_OR: return N_OR;
  case OP_XOR: return N_XOR;
  case OP_NOT: return N_NOT;
  case OP_NEG: return N_NEG;
  default: die("internal: no MBA for %s", op_name[op]);
  }
}

void mba_live(Module *m, Rng *r, u8 op, const char *x, const char *y, const char *const *live, u32 nlive, u32 depth, Buf *out) {
  start(m, r, depth + 1);
  op = from_ir(op);
  N a = node(N_VAR, 0, 0, 0, x), b = op >= N_NOT ? a : node(N_VAR, 0, 0, 0, y);
  while (g.nlive < MIN(nlive, LEN(g.live))) g.live[g.nlive] = node(N_VAR, 0, 0, 0, live[g.nlive]), g.nlive++;
  N e = rewrite(op, a, b, depth);
  check(e, op, a, b, 0), emit(e, out);
}

void mba_expr(Rng *r, u8 op, const char *x, const char *y, u32 depth, Buf *out) { mba_live(NULL, r, op, x, y, NULL, 0, depth, out); }

void mba_keyed(Module *m, Rng *r, u8 op, const char *x, const char *y, u32 depth, Buf *out) {
  mba_live(m, r, op, x, y, NULL, 0, depth, out);
}

static void constant(Module *m, Rng *r, u64 v, bool base, Buf *out) {
  start(m, r, 1), g.base = base;
  N e = hidden(v);
  check(e, N_CONST, 0, 0, v), emit(e, out), g.base = false;
}

void hard_const(Module *m, Rng *r, u64 v, Buf *out) { constant(m, r, v, true, out); }
void hard_secret(Module *m, Rng *r, u64 v, Buf *out) { constant(m, r, v, false, out); }
