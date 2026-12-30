#ifndef SECREC_HARD_H
#define SECREC_HARD_H
#include "ir.h"

typedef struct {
  const char *(*name)(void *ctx, u32 value);
  void *ctx;
  Rng *rng;
  u32 strength;
} Irc;

void irc_type(const Module *m, const Ins *i, Buf *out);
void irc_ctor(Buf *out, const char *name, const char *label);
void irc_ins(Module *m, Fn *f, u32 value, const Irc *c, Buf *out);

void irc_region(Module *m, Fn *f, const u32 *blk, u32 nblk, const Irc *c,
                void (*leave)(void *ctx, u32 from, u32 to, Buf *out), Buf *out);

void irc_phis(Module *m, Fn *f, u32 from, u32 to, const Irc *c, Buf *out);

void irc_fn(Module *m, Fn *f, u32 strength);
void irc_hard(Module *m, Fn *f, u32 strength, u32 heat);
bool hard_ins(Module *m, Fn *f, u32 value, const Irc *c, Buf *out);
const char *hard_address(Module *m, Rng *r, u32 sym);

const char *hard_ident(Module *m);
bool hard_twice(const char *name);
void hard_reserve(Module *m, const char *used);

const char *hard_label(Module *m, const char *id);

const char *hard_str(Module *m, u32 sym);
const char *hard_str_keyed(Module *m, u32 sym, const u8 key[32], const char *key_expr);

void hard_pair(Module *m, Rng *r, const char **factor, const char **inverse, const char **other);
void hard_const(Module *m, Rng *r, u64 v, Buf *out);
void hard_secret(Module *m, Rng *r, u64 v, Buf *out);
void hard_open(Module *m);
const char *hard_watch(Module *m, Rng *r, u64 *value);
const char *hard_check(Module *m);

void mba_expr(Rng *r, u8 op, const char *x, const char *y, u32 depth, Buf *out);
void mba_keyed(Module *m, Rng *r, u8 op, const char *x, const char *y, u32 depth, Buf *out);
void mba_live(Module *m, Rng *r, u8 op, const char *x, const char *y, const char *const *live, u32 nlive, u32 depth, Buf *out);
#endif
