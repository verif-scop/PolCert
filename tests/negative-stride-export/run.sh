#!/usr/bin/env bash
# Regression test: the OpenScop that `polopt --extract-only` exports (the
# input of Pluto) must describe the loop that was written, also when the
# loop has a stride other than 1 (the instruction's slot variables are not
# the domain iterators then).
# usage: tests/negative-stride-export/run.sh [path/to/polopt]
set -u
here=$(cd "$(dirname "$0")" && pwd)
polopt=${1:-$here/../../polopt}
fail=0
scop() { "$polopt" --extract-only "$here/inputs/$1.loop" 2>&1; }
check() { # name pattern description
  if scop "$1" | grep -qF -- "$2"; then echo "ok   $1: $3"; else echo "FAIL $1: $3"; fail=1; fi
}
check pos     'A[$i0] = 1;'                              'ascending body unchanged'
check neg     'A[N + -1 * $i0 + -1] = 1;'                'descending body is A[N-1-i0]'
check dep     'A[N + -1 * $i0 + -2] = A[N + -1 * $i0 + -2 + 1] + 1;' 'descending flow dependence'
check stride2 'A[2 * $i0] = 1;'                          'stride 2 body is A[2*i0]'
# access relation of the write (columns: out, array, i0, N, 1)
if [ "$(scop neg | grep -A3 '^WRITE' | tail -1 | tr -s '\t ' ' ')" = " 0 0 -1 -1 1 -1" ]; then
  echo "ok   neg: WRITE access is N-1-i0"; else echo "FAIL neg: WRITE access"; fail=1; fi
if [ "$(scop neg | grep -A3 '^WRITE' | tail -1)" = "$(scop pos | grep -A3 '^WRITE' | tail -1)" ]; then
  echo "FAIL neg export equals pos export"; fail=1; fi
exit $fail
