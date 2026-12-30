#ifndef SECREC_IR_H
#define SECREC_IR_H
#include "util.h"

typedef enum { T_VOID, T_I8, T_I16, T_I32, T_I64, T_I128, T_F32, T_F64, T_PTR, T_NAT } Ty;

#define IR_OPS(X) \
  X(NOP) X(CONST) X(PARAM) X(SLOT) X(ADDR) X(PHI) X(COPY) \
  X(ADD) X(SUB) X(MUL) X(UDIV) X(SDIV) X(UREM) X(SREM) \
  X(AND) X(OR) X(XOR) X(SHL) X(LSHR) X(ASHR) X(NEG) X(NOT) \
  X(EQ) X(NE) X(ULT) X(ULE) X(SLT) X(SLE) X(SELECT) \
  X(TRUNC) X(ZEXT) X(SEXT) \
  X(FADD) X(FSUB) X(FMUL) X(FDIV) X(FNEG) X(FEQ) X(FNE) X(FLT) X(FLE) \
  X(S2F) X(U2F) X(F2S) X(F2U) X(F2F) X(BITCAST) \
  X(PADD) X(P2I) X(I2P) \
  X(LOAD) X(STORE) X(MCOPY) X(MSET) \
  X(NATIVE) X(CALL) X(ICALL) \
  X(JMP) X(BR) X(SWITCH) X(RET) X(UNREACHABLE)
typedef enum {
#define X(n) OP_##n,
  IR_OPS(X)
#undef X
  OP_COUNT
} Op;

enum { IF_VOLATILE = 1, IF_PURE = 2, IF_READS = 4, IF_NORETURN = 8, IF_LIKELY = 16, IF_UNLIKELY = 32,
       IF_RESTRICT = 64, IF_CONST = 128 };

typedef struct {
  u8 op, ty;
  u16 flags;
  u32 ct;
  u32 a, b, c;
  u32 sym, sig, align;
  u32 list, nlist;
  u32 t[2];
  u32 line;
  u64 imm, hi;
  const char *text;
} Ins;

typedef struct {
  VecU ins;
  VecU pred;
  u32 loop, depth;
  u8 hot;
  u8 power, sens, clones;
  float freq;
} Block;

typedef struct { const char *name; u32 size, align; } Ctype;
typedef struct { u8 ty; bool agg; u32 ct; } Slot;
typedef struct { Slot ret; Slot *arg; u32 narg; bool variadic; } Sig;

typedef struct { u32 off, sym; i64 add; } Reloc;
typedef enum { SYM_FUNC, SYM_DATA, SYM_TLS, SYM_STR } SymKind;
typedef struct {
  SymKind kind;
  const char *name;
  u32 sig, fn;
  const u8 *bytes;
  u32 size, elem;
  u32 align;
  u8 flags;
  const Reloc *rel;
  u32 nrel;
  const char *std;
} Sym;
enum { SYM_PRIVATE = 1, SYM_IMAGE = 2, SYM_CONST = 4, SYM_MOVED = 8, SYM_RELOC = 16 };

typedef enum { L_NONE, L_FAST, L_BALANCED, L_MAX } Level;

typedef struct {
  const char *name, *src;
  u32 sym, sig;
  Level level;
  u32 line;
  Vec(Ins) ins;
  Vec(Block) blk;
  VecU pool;
  Vec(u64) cases;
  const char **param;
  Buf body;
  u8 flags, sens;
  float freq;
} Fn;
enum { FN_SYNTH = 1, FN_GONE = 2, FN_INTERNAL = 4, FN_SEALED = 8 };

typedef struct {
  Seed seed;
  Level level;
  u32 vms;
  bool strings, stats;
  const char *cc;
  bool small;
} Opts;

typedef struct {
  Opts opt;
  Vec(Ctype) ct;
  Vec(Sig) sig;
  Vec(Sym) sym;
  Vec(Fn) fn;
  Buf head;
  Buf tail;
  void *front;
} Module;

extern const char *const op_name[OP_COUNT], *const ty_name[10];
u32 ty_size(const Module *m, const Ins *i);
bool op_is_term(u8 op);
bool op_has_effect(const Ins *i);
u32 ir_new(Fn *f, Ins i);
u32 ir_add(Fn *f, u32 block, Ins i);
u32 ir_list(Fn *f, const u32 *v, u32 n);
u32 ir_uses(Fn *f, Ins *i, u32 **out, u32 max);
u32 ir_succ(const Fn *f, u32 block, const u32 **out);
void ir_preds(Fn *f);
bool ir_verify(const Module *m, Fn *f, Buf *why);
void ir_dump(const Module *m, Fn *f, Buf *out);

void front_load(Module *m, const char *path, char **ccargs, u32 nccargs);
void front_splice(Module *m, Buf *out);

void opt_run(Module *m, Fn *f);

typedef struct {
  u32 cost, slots, sites, group;
  u8 traits;
  bool taken, reached, cyclic, final;
} FnInfo;
enum { HAS_FRAME = 1, HAS_JUMPS = 2, HAS_ASM = 4 };
typedef struct { u32 from, to; double share; } CallSite;
typedef struct { Vec(FnInfo) fn; Vec(CallSite) site; double total; } Graph;

const Graph *whole_graph(Module *m);
void whole_inline(Module *m);
void whole_cut(Module *m);
void whole_run(Module *m);
void whole_place(Module *m);
void whole_finish(Module *m);

void vm_build(Module *m);

void hard_build(Module *m);
#endif
