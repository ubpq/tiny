#ifndef SECREC_FRONT_H
#define SECREC_FRONT_H
#include "hard.h"

void front_parse(Module *m, const char *path, char **arg, u32 narg);
void front_lower(Module *m, bool program, char *const *keep, u32 nkeep);
void front_prune(Module *m);
bool front_main(const Module *m);
#endif
