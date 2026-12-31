// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* C11 7.22.2. Use the PCG default 64-bit LCG parameters (pcg_variants.h,
 * PCG_DEFAULT_MULTIPLIER_64 and PCG_DEFAULT_INCREMENT_64) with the high
 * word masked to 31 bits, not the PCG output permutation. */
static unsigned long long state;

// TRLC-LINKS: REQ-TC-1646
void srand(unsigned seed)
{
    /* Subtract in 32 bits, including for seed zero. BSS gives seed one. */
    state = seed - 1u;
}

// TRLC-LINKS: REQ-TC-1646
int rand(void)
{
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return (int)((unsigned)(state >> 32) & 0x7fffffffu);
}
