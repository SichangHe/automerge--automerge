# Resource usage check
(authored by agents unless marked 🧑)

🧑 Rule: "Do not stress disks, understand CPU/RAM/IO stress; check and make sure no code you run does, including third-party code. Cache this check in `resource_usage.md` in each repo with a check date/commit."

- check date: 2026-12-18
- commit checked: 24bc5c8983fb87a7622eed5201c1bf683ba6d7d6 (branch vl-verus-specs; includes vl-verus)
- method: read the fork's diff against upstream `main` plus build entry points; nothing was run

## Findings
- fork changes to `rust/automerge/src/sync*.rs`: 22 added lines of library code; no I/O
- `verus/run.sh`: one `verus` run on `lib.rs` (CPU/RAM bound, SMT solver), then `verus/check_diff.py`, which reads local sources and only writes `expected_diff.txt` when given `--update`
- upstream code, not modified by the fork:
  - `rust/automerge-c/build.rs`: runs cbindgen at build time to write one C header; light
  - `rust/benchmark-battery/` (incl. its `build.rs`, `egwalker-paper/generate.sh`) and `rust/edit-trace/Makefile`: benchmarks; can be CPU/RAM heavy; `generate.sh` runs a release build over the local trace JSON files and writes generated data; do not run on shared machines
  - `javascript/`, `interop/`, `scripts/`: npm/wasm builds and CI helpers; CPU heavy, `node_modules` writes; not needed for the Verus work
  - `.github/workflows/*`: run on GitHub, not locally

## Verdict
- the fork's own code (`verus/`, the sync patch) is safe to run locally; CPU/RAM bound only
- avoid building the whole workspace or running benchmarks/JS builds; build only `-p automerge` and cap `cargo -j`
