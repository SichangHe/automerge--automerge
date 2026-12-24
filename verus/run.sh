#!/bin/sh
# Verify the model and the conformance proofs, then check the copied code against the original source.
# Verus 0.2026.11.13 needs the Rust toolchain 1.99.1 (`rustup toolchain install 1.99.1`); it refuses other versions.
set -e
cd "$(dirname "$0")"
VERUS=${VERUS:-verus}
$VERUS --crate-type lib lib.rs 2>&1 | grep -E "^error|verification results"
python3 -I check_diff.py
