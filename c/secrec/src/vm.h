#ifndef SECREC_VM_H
#define SECREC_VM_H
#include "ir.h"

typedef struct { u32 head, parent, depth, size, trip; VecU blk; bool calls; } Loop;
typedef Vec(Loop) Loops;

void opt_clean(Module *m, Fn *f);
void opt_loops(Module *m, Fn *f, Loops *out);
void opt_split(Module *m, Fn *f);
void opt_inline(Module *m);
u32 opt_edge(Fn *f, u32 from, u32 to);
void opt_repair(Module *m, Fn *f, u32 value, const u32 *block, const u32 *def, u32 n);
u32 opt_cost(const Fn *f);
#endif
