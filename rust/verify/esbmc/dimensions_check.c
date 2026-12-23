/* C translation of `limits::check_dimensions` (rust/src/limits.rs) for ESBMC v8.9. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern int nondet_int(void);
extern size_t nondet_size(void);
extern void __ESBMC_assume(_Bool);

#define MAX_BAND_BYTES 2147483648ULL /* 2 GiB */

static _Bool check_dimensions(int32_t n_depth, int32_t n_cols, int32_t n_rows, size_t elem_size, size_t *out_elems) {
  if (n_depth <= 0 || n_cols <= 0 || n_rows <= 0 || elem_size == 0) {
    return 0;
  }
  uint64_t rc = (uint64_t)(uint32_t)n_cols * (uint64_t)(uint32_t)n_rows;
  uint64_t num_elems = 0;
  if (__builtin_mul_overflow(rc, (uint64_t)(uint32_t)n_depth, &num_elems)) {
    return 0;
  }
  uint64_t band_bytes = 0;
  if (__builtin_mul_overflow(num_elems, (uint64_t)elem_size, &band_bytes)) {
    return 0;
  }
  if (band_bytes > MAX_BAND_BYTES || num_elems > (uint64_t)SIZE_MAX) {
    return 0;
  }
  *out_elems = (size_t)num_elems;
  return 1;
}

int main(void) {
  int32_t d = nondet_int();
  int32_t c = nondet_int();
  int32_t r = nondet_int();
  size_t e = nondet_size();
  __ESBMC_assume(d >= 1 && d <= 4);
  __ESBMC_assume(e == 1u || e == 2u || e == 4u || e == 8u);
  size_t n = 0;
  if (check_dimensions(d, c, r, e, &n)) {
    assert(d > 0 && c > 0 && r > 0);
    assert((uint64_t)n * (uint64_t)e <= MAX_BAND_BYTES);
    assert((uint64_t)n <= (uint64_t)INTPTR_MAX);
  }
  return 0;
}
