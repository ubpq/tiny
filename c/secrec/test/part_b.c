#include <math.h>
#include <stdlib.h>
#include "part.h"

struct Shape { int sides; double size; };
static int state = 5;
static const double secret_ratio = 2.718281828459045;
static const char *const kinds[] = {"degenerate object", "line segment", "two sided thing", "triangle shape", "square shape"};

static int next(int k) { return state = (state * 131 + k) % 65521; }

Shape *part_shape(int sides, double size) {
  Shape *s = malloc(sizeof *s);
  *s = (Shape){sides, size};
  return s;
}
double part_area(const Shape *s) { return s->sides * s->size * s->size / (4 * tan(3.141592653589793 / s->sides)) + secret_ratio; }
const char *part_name(const Shape *s) { return kinds[s->sides % 5]; }
void part_free(Shape *s) { free(s); }
int part_step(int k) { return k > part_limit ? 0 : next(k) + next(k ^ 0x1357); }
