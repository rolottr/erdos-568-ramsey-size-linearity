#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check SHA256SUMS
if grep -nE '\b(sorry|admit|native_decide)\b' ./*.lean checks/*.lean; then
  echo 'Forbidden Lean proof token' >&2
  exit 1
else
  test "$?" -eq 1
fi

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/DegreeSum.olean ]]; then
  ./checks/cache.sh
fi
lake build E568
lake env leanchecker E568
python3 checks/audit.py
./checks/finite.sh
