#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The counting script writes constants alongside its own source.
cp count/verify.py "$tmp/"
python3 "$tmp/verify.py" --control
status=0
python3 "$tmp/verify.py" --self-test > "$tmp/fault" || status=$?
test "$status" -eq 10
grep -Fx 'VIOLATION: last part too small for the bad-fiber bound' "$tmp/fault"
python3 "$tmp/verify.py" | tee "$tmp/counts"
grep -q '6521159894266768cb49b090d283b43d53123f425f8b79c4fb2de57b9571681a' "$tmp/counts"
cmp count/constants.json "$tmp/constants.json"

python3 spectral/verify.py --self-test
python3 spectral/verify.py --write-constants "$tmp/spectral.json"
cmp spectral/constants.json "$tmp/spectral.json"
echo 'Gate 0 passed for both verifiers, including controls and constants.'
