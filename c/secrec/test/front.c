#include <secrec.h>

#pragma pack(push, 1)
typedef struct { unsigned char tag; int value; } Entry;
#pragma pack(pop)

int read_entry(int) SECREC_NONE, step(int);
static int next(void) { static int n = 3; return ++n; }

#ifndef FRONT_CLIENT
int values[] = {7, 11};
Entry entry = {1, 23};
int read_entry(int i) { return entry.value + values[i] + next(); }
inline int step(int x) { return x + entry.value; }
#endif

#ifndef FRONT_LIBRARY
int main(void) {
  extern int values[];
  extern int puts(const char *);
  if (read_entry(1) != 38 || step(values[0]) != 30) return 1;
#ifdef FRONT_CLIENT
  if (next() != 4) return 2;
#else
  if (next() != 5) return 2;
#endif
  return puts("ok") < 0;
}
#endif
