#include "strip.h"

LaneUse lane_use(const Fn *f, const Ins *i) {
  (void)f;
  return (LaneUse){i->flags & IF_PURE ? LANE_PURE : LANE_OTHER, 0, 0};
}
