#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# check.sh ABSOLUTE_SCRATCH_OUTPUT [SHARC_CC] [SHARC_DBG]
set -euo pipefail
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
out=${1:?provide an absolute output directory outside the repository}
case "$out" in /*) ;; *) echo 'output must be absolute' >&2; exit 2;; esac
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
case "$out/" in "$root/"*) echo 'output must be outside the repository' >&2; exit 2;; esac
cc=${2:-$root/target/release/sharc-cc}
dbg=${3:-$root/../open-sharc-sim/target/release/sharc-dbg}
export TMPDIR="$out" SIR_CLOCK_CACHE=0
for test in io spi; do
    mkdir -p "$out/$test"
    ${CC:-cc} -std=c11 -Wall -Wextra -Werror -O2 "$here/test_$test.c" -o "$out/$test/native"
    "$out/$test/native"
    "$cc" -mcpu=adsp-21489 -O2 "$here/test_$test.c" -Map "$out/$test/test.map" -o "$out/$test/test.elf" >"$out/$test/build.log" 2>&1
    printf 'c 20000000\nregs\nq\n' | "$dbg" -mcpu=adsp-21489 --exact "$out/$test/test.elf" >"$out/$test/run.log" 2>&1
    grep -q 'Idle at' "$out/$test/run.log"
    grep -Eq 'R0 +0x0+ +fix 0([[:space:]]|$)' "$out/$test/run.log"
done
echo '21489 serial/DAI and SPI/DPI arithmetic and field-preservation tests passed (native and target).'
