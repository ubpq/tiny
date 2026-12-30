#ifndef SECREC_BUILD_H
#define SECREC_BUILD_H
#include "guard.h"

#define PASSES(X) X(inline) X(cut) X(opt) X(mem) X(place) X(strip) X(vm) X(hard) X(guard) X(strings)
enum {
#define X(n) PASS_##n,
  PASSES(X)
#undef X
  PASS_COUNT
};
typedef struct {
  Opts opt;
  char *const *in, *const *flag, *const *keep;
  u32 nin, nflag, nkeep;
  const char *key, *dump;
  bool pass[PASS_COUNT];
  bool plain;
} Build;

void build_init(Build *b);
bool build_pass(Build *b, const char *names, bool on);
void build_seed(Build *b, const char *text);
bool build_run(const Build *b, Module *m, Buf *out);
#endif
