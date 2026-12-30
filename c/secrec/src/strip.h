#ifndef SECREC_STRIP_H
#define SECREC_STRIP_H
#include "vm.h"

u32 strip_nests(Module *m, Fn *f);

typedef struct {
  Module *m;
  Fn *f;
  Rng *rng;
  VecU *entry;
  u32 (*word)(void *ctx, u8 ty, u64 value);
  void *ctx;
} Lane;
typedef enum { LANE_OTHER, LANE_PURE, LANE_LOAD, LANE_STORE } LaneKind;
typedef struct { LaneKind kind; u32 bytes, address; } LaneUse;

LaneUse lane_use(const Fn *f, const Ins *i);
bool lane_blend(Lane *l, u32 value, VecU *before);
#endif
