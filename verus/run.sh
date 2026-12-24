#!/bin/sh
# Verify the model and the conformance proofs, then check the copied code against the original source.
# Checked with Verus 0.2026.12.06.d8ac11a, which needs the Rust toolchain 1.100.1. Verus 0.2026.11.13 and older do not have all library facts used.
set -e
cd "$(dirname "$0")"
VERUS=${VERUS:-verus}
$VERUS --crate-type lib lib.rs 2>&1 | grep -E "^error|verification results"
python3 -I check_diff.py
