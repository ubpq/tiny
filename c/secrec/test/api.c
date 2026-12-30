#ifdef __SECREC__
int main(int argc, char **argv) { return argc - API_ARGC; }
#else
#include "../include/secrec.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static pid_t owner;
static void cleanup(void) {
  if (getpid() != owner) dprintf(2, "inherited cleanup\n");
}

#define check(x) do { if (!(x)) return fprintf(stderr, "api.c:%d: %s\n%s", __LINE__, #x, error ? error : ""), 1; } while (0)

int main(void) {
  const char *files[] = {__FILE__};
  char *flags[] = {"-DAPI_ARGC=1"};
  SecrecOptions o = {.seed = "api", .flags = flags, .nflags = 1};
  char *code = "", *error = NULL, *again = NULL;
  owner = getpid();
  check(!atexit(cleanup));
  check(secrec_protect(NULL, NULL, 0, &code, &error) && !code && error && *error);
  free(error), error = NULL;
  check(secrec_protect(&o, files, 1, NULL, NULL));
  check(secrec_protect(&(SecrecOptions){.nflags = 1}, files, 1, &code, NULL) && !code);
  FILE *pending = tmpfile();
  check(pending && fputs("pending", pending) >= 0);
  check(secrec_protect(NULL, files, 1, &code, &error) && !code && error);
  check(strstr(error, "api.c:") && strstr(error, "API_ARGC") && !strstr(error, "inherited cleanup"));
  check(lseek(fileno(pending), 0, SEEK_CUR) == 0);
  fclose(pending);
  free(error), error = NULL;
  check(!secrec_protect(&o, files, 1, &code, &error) && code && *code);
  check(error && strstr(error, "warning:"));
  check(!secrec_protect(&o, files, 1, &again, NULL) && again && !strcmp(code, again));
  check(fputs(code, stdout) >= 0 && !fflush(stdout));
  free(code), free(again), free(error);
  return 0;
}
#endif
