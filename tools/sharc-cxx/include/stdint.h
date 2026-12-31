// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
typedef int int32_t, intptr_t, int_least16_t, int_least8_t;
typedef unsigned uint32_t, uintptr_t, uint_least16_t, uint_least8_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
#define INT32_MAX 2147483647
#define INT32_MIN (-2147483647 - 1)
#define UINT32_MAX 4294967295u
#define UINT32_C(x) x##U
#define INT32_C(x) x
