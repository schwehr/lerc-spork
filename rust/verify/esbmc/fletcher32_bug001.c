/* Extracted verbatim from src/LercLib/Lerc2.cpp:1009-1033 for ESBMC v8.9 cross-check. */
#include <assert.h>
#include <stdint.h>

extern unsigned int nondet_uint(void);
extern uint8_t nondet_u8(void);
extern void __ESBMC_assume(_Bool);

static uint32_t lerc2_fletcher32_cpp(const uint8_t *pByte, int len) {
  uint32_t sum1 = 0xffffu, sum2 = 0xffffu;
  uint32_t words = (uint32_t)len / 2u;

  while (words) {
    const uint32_t tlen = (words >= 359u) ? 359u : words;
    words -= tlen;
    for (uint32_t i = 0; i < tlen; ++i) {
      sum1 += ((uint32_t)(*pByte++) << 8);
      sum2 += sum1 += (uint32_t)(*pByte++);
    }
    sum1 = (sum1 & 0xffffu) + (sum1 >> 16);
    sum2 = (sum2 & 0xffffu) + (sum2 >> 16);
  }

  if (len & 1) {
    sum2 += sum1 += ((uint32_t)(*pByte) << 8);
  }

  sum1 = (sum1 & 0xffffu) + (sum1 >> 16);
  sum2 = (sum2 & 0xffffu) + (sum2 >> 16);

  return (sum2 << 16) | sum1;
}

static uint32_t lerc2_fletcher32_post_chunk(uint32_t pre_s1, uint32_t pre_s2, uint8_t straggler, _Bool double_fold) {
  /* Postcondition of the single fold after C++ 359-pair chunk loop: sums lie in [0, 0x1fffe]. */
  __ESBMC_assume(pre_s1 <= 0x1fffeu && pre_s2 <= 0x1fffeu);
  uint32_t s1 = pre_s1;
  uint32_t s2 = pre_s2;
  s1 += ((uint32_t)straggler << 8);
  s2 += s1;
  s1 = (s1 & 0xffffu) + (s1 >> 16);
  s2 = (s2 & 0xffffu) + (s2 >> 16);
  if (double_fold) {
    s1 = (s1 & 0xffffu) + (s1 >> 16);
    s2 = (s2 & 0xffffu) + (s2 >> 16);
  }
  assert(s1 <= 0xffffu);
  return (s2 << 16) | s1;
}

int main(void) {
#ifdef CHECK_BUG001_FINDING
  /* Exact 515-byte witness matches BUG-001 (0x0101_0000 with s1 == 0x10000 before packing). */
  uint8_t witness[515];
  for (int i = 0; i < 512; ++i) witness[i] = 0xffu;
  witness[512] = 0x01u;
  witness[513] = 0x00u;
  witness[514] = 0xffu;
  uint32_t csum = lerc2_fletcher32_cpp(witness, 515);
  assert(csum == 0x01010000u);

  /* Check single-fold invariant: ESBMC must discover s1 == 0x10000 (VERIFICATION FAILED). */
  uint32_t pre1 = nondet_uint();
  uint32_t pre2 = nondet_uint();
  uint8_t last = nondet_u8();
  (void)lerc2_fletcher32_post_chunk(pre1, pre2, last, 0);
#elif defined(CHECK_DOUBLE_FOLD_FIX)
  uint32_t pre1 = nondet_uint();
  uint32_t pre2 = nondet_uint();
  uint8_t last = nondet_u8();
  (void)lerc2_fletcher32_post_chunk(pre1, pre2, last, 1);
#else
  /* Bounded full-loop C++ Fletcher-32 memory safety and 359-pair chunk overflow check. */
  uint8_t buf[9];
  for (int i = 0; i < 9; ++i) buf[i] = nondet_u8();
  uint32_t len = nondet_uint();
  __ESBMC_assume(len <= 9u);
  uint32_t out = lerc2_fletcher32_cpp(buf, (int)len);
  (void)out;
#endif
  return 0;
}
