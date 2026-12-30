#ifndef SECREC_H
#define SECREC_H

#ifdef __SECREC__
#define SECREC __attribute__((__secrec_max__))
#define SECREC_SEALED __attribute__((__secrec_sealed__))
#define SECREC_NONE __attribute__((__secrec_none__))
int secrec_ok(void);
int secrec_unlock(const char *path);
#else
#define SECREC
#define SECREC_SEALED
#define SECREC_NONE
static inline int secrec_ok(void) { return 1; }
static inline int secrec_unlock(const char *path) { return (void)path, 0; }
#endif

enum { SECREC_UNLOCKED, SECREC_MISSING, SECREC_INVALID, SECREC_EXPIRED, SECREC_MACHINE };

typedef enum { SECREC_BALANCED, SECREC_FAST, SECREC_MAX } SecrecLevel;
typedef struct {
  SecrecLevel level;
  int small;
  const char *key, *seed, *cc;
  char *const *flags;
  unsigned nflags;
} SecrecOptions;

#ifdef __cplusplus
extern "C"
#endif
int secrec_protect(const SecrecOptions *options, const char *const *files, unsigned nfiles, char **code, char **error);
#endif
