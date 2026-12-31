// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
#include <stddef.h>
#ifdef __cplusplus
extern "C" {
#endif
#if defined(__SHARC__) && !defined(__cplusplus) && !defined(__clang__)
#define __SHARC_BLOCK __attribute__((sharc_block))
#else
#define __SHARC_BLOCK
#endif
void *memcpy(void *, const void *, size_t) __SHARC_BLOCK;
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t) __SHARC_BLOCK;
#undef __SHARC_BLOCK
int memcmp(const void *, const void *, size_t);
#ifdef __cplusplus
}
#endif
