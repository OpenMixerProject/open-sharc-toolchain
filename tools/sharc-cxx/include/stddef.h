// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
typedef unsigned size_t;
typedef int ptrdiff_t;
#define NULL 0
#ifdef __cplusplus
#define offsetof(T, member) (__builtin_offsetof(T, member) / 4u)
#else
#define offsetof(T, member) __builtin_offsetof(T, member)
#endif
