#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "part.h"

static unsigned state = 0x2545f491;
static const unsigned long rounds[4] = {0x428a2f98d728ae22ul, 0x7137449123ef65cdul, 0xb5c0fbcfec4d3b2ful, 0xe9b5dba58189dbbcul};
int part_limit = 7331;

static unsigned next(void) { return state = state * 48271u + 11; }

static unsigned long private_digest(const char *s) {
  unsigned long h = 0x51ed270b9f4a7c15ul;
  for (size_t i = 0; s[i]; i++) h = (h ^ (unsigned char)s[i]) * 0xff51afd7ed558ccdul + rounds[i & 3];
  return h ^ h >> 33;
}

static int private_check(const char *name, const char *serial) {
  unsigned long h = private_digest(name);
  char want[20];
  snprintf(want, sizeof want, "%04lx-%04lx", h & 0xffff, h >> 48);
  return !strcmp(want, serial);
}

int main(int argc, char **argv) {
  if (argc == 3) {
    puts(private_check(argv[1], argv[2]) ? "Serial number accepted" : "Serial number rejected");
    return 0;
  }
  printf("%016lx %u\n", private_digest("anonymous customer"), next());
  Shape *s = part_shape(3, 1.5);
  printf("%s %.3f %d\n", part_name(s), part_area(s), part_limit);
  part_free(s);
  for (unsigned i = 0; i < 3; i++) printf("%d ", part_step((int)(next() % 1000)));
  puts("");
  if (argc == 2 && !strcmp(argv[1], "open sesame 4711")) puts("Hidden entrance found");
  return part_step(0) % 7;
}
