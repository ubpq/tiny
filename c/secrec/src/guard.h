#ifndef SECREC_GUARD_H
#define SECREC_GUARD_H
#include "ir.h"

enum { GUARD_VM = 1, GUARD_TRACED = 2, GUARD_OFF = 4 };
enum { UNLOCK_OK, UNLOCK_MISSING, UNLOCK_INVALID, UNLOCK_EXPIRED, UNLOCK_MACHINE };

typedef struct { u8 sign[32], content[32], pub[32]; } Key;

void guard_use(Module *m, const Key *k, u32 flags);
const char *guard_code(Module *m);
const char *guard_data(Module *m);
typedef struct { const char *name; u64 word, mul, add; } Turn;
Turn guard_turn(Module *m, u64 a, u64 b);
const char *guard_key(Module *m, u64 *value);
const char *guard_ok(Module *m, u64 *value);
const char *guard_unlock(Module *m, u64 *value);
const char *guard_stop(Module *m);
void guard_seal(Module *m, const char *name, u64 id, const void *data, u32 n, Buf *out);
const char *guard_open(Module *m);
const char *guard_wipe(Module *m);
bool guard_build(Module *m);
bool guard_finish(const char *in, const char *out, const char *identity);

void key_load(Key *k, const char *path, bool create);
int license_main(int argc, char **argv);
#endif
