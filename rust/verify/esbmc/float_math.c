/* C translation of pure-core `abs_f64`, `floor_f64`, `round_f64` (`rust/src/limits.rs`) for ESBMC v8.9. */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

extern double nondet_double(void);
extern void __ESBMC_assume(_Bool);

static uint64_t f64_to_bits(double x) {
  uint64_t b = 0;
  memcpy(&b, &x, sizeof(b));
  return b;
}

static double f64_from_bits(uint64_t b) {
  double x = 0.0;
  memcpy(&x, &b, sizeof(x));
  return x;
}

static double abs_f64_c(double x) {
  return f64_from_bits(f64_to_bits(x) & 0x7fffffffffffffffULL);
}

static double floor_f64_c(double x) {
  uint64_t bits = f64_to_bits(x);
  int32_t exp = (int32_t)((bits >> 52) & 0x7ffULL) - 1023;
  if (exp >= 52) return x;
  if (exp < 0) {
    if ((bits & 0x7fffffffffffffffULL) == 0ULL) return x;
    return (bits >> 63) ? -1.0 : 0.0;
  }
  uint64_t frac_mask = (1ULL << (52 - exp)) - 1ULL;
  if ((bits & frac_mask) == 0ULL) return x;
  double trunc = f64_from_bits(bits & ~frac_mask);
  return (bits >> 63) ? (trunc - 1.0) : trunc;
}

static double round_f64_c(double x) {
  uint64_t bits = f64_to_bits(x);
  uint64_t sign = bits & (1ULL << 63);
  uint64_t abs_bits = bits & 0x7fffffffffffffffULL;
  int32_t exp = (int32_t)((bits >> 52) & 0x7ffULL) - 1023;
  if (exp >= 52) return x;
  if (exp < 0) {
    return (abs_bits < 0x3fe0000000000000ULL)
        ? f64_from_bits(sign)
        : f64_from_bits(sign | 0x3ff0000000000000ULL);
  }
  uint64_t half_bit = 1ULL << (51 - exp);
  uint64_t frac_mask = (1ULL << (52 - exp)) - 1ULL;
  double trunc = f64_from_bits(bits & ~frac_mask);
  if (bits & half_bit) {
    return sign ? (trunc - 1.0) : (trunc + 1.0);
  }
  return trunc;
}

int main(void) {
  double x = nondet_double();

#ifdef CHECK_ABS
  double a = abs_f64_c(x);
  assert((f64_to_bits(a) >> 63) == 0ULL);
  assert(f64_to_bits(a) == (f64_to_bits(x) & 0x7fffffffffffffffULL));
  if (!isnan(x)) {
    assert(a >= 0.0);
  }
#endif

#ifdef CHECK_FLOOR
  double f = floor_f64_c(x);
  if (isnan(x) || isinf(x)) {
    assert(f64_to_bits(f) == f64_to_bits(x));
  } else {
    assert(!isnan(f) && !isinf(f));
    assert(f <= x);
    if (abs_f64_c(x) < 4503599627370496.0 /* 2^52 */) {
      assert(x < f + 1.0);
    } else {
      assert(f64_to_bits(f) == f64_to_bits(x));
    }
  }
#endif

#ifdef CHECK_ROUND
  double r = round_f64_c(x);
  if (isnan(x) || isinf(x)) {
    assert(f64_to_bits(r) == f64_to_bits(x));
  } else {
    double diff = abs_f64_c(r - x);
    assert(diff <= 0.5);
    assert((f64_to_bits(r) >> 63) == (f64_to_bits(x) >> 63));
  }
#endif
  return 0;
}
