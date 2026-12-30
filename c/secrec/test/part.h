#ifndef PART_H
#define PART_H
typedef struct Shape Shape;
extern int part_limit;
Shape *part_shape(int sides, double size);
double part_area(const Shape *s);
const char *part_name(const Shape *s);
void part_free(Shape *s);
int part_step(int k);
#endif
