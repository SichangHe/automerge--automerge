# Resource usage check
(authored by agents unless marked 🧑)

🧑 Rule: "Do not stress disks, understand CPU/RAM/IO stress; check and make sure no code you run does, including third-party code. Cache this check in `resource_usage.md` in each repo with a check date/commit."

- check date: 2026-12-18; benchmarks, JS builds and CI scripts read in detail 2026-12-23
- commit checked: 24bc5c8983fb87a7622eed5201c1bf683ba6d7d6 (branch vl-verus-specs; includes everything on vl-verus, so this file is on both)
- method: read the fork's diff against upstream `main` plus build entry points; nothing was run

## Findings
- fork changes to `rust/automerge/src/sync*.rs`: 22 added lines of library code; no I/O
- `verus/run.sh`: one `verus` run on `lib.rs` (CPU/RAM bound, SMT solver), then `verus/check_diff.py`, which reads local sources and only writes `expected_diff.txt` when given `--update`
- upstream code, not modified by the fork:
  - `rust/automerge-c/build.rs`: runs cbindgen at build time to write one C header; light
  - `rust/Cargo.toml` release profile: `lto = true`, `codegen-units = 1`; every release build has a slow, RAM-heavy link step
  - `rust/benchmark-battery/`: runs benchmarks one after another on one thread
    - reads committed data (about 100 MB in `data/` and `egwalker-paper/`), writes one JSON result and a small report (default: a new directory under the system temp directory, never removed); no disk stress
    - default `--tier fast`: about 18 s on upstream's reference machine, per its README; `--tier slow` and `--tier all` have no stated time or RAM bound
    - `egwalker-paper/generate.sh`: release build, then converts the local traces one at a time and overwrites the matching `.am` files, which are tracked by git
  - `rust/edit-trace/`: Criterion benchmark, single workload over a 3 MB trace held in memory; `make wasm` and `make js` first run npm installs and a wasm release build
  - `rust/hexane/benches/`: in-memory microbenchmarks, up to 1,000,000 items; many cases capped at 3 to 10 s each, so the full set takes minutes of CPU; no file I/O found
  - `javascript/scripts/build.mjs`: nightly release build of the wasm crate that also rebuilds the Rust standard library, then `wasm-bindgen` three times, `tsc` and `esbuild`; CPU/RAM heavy in the build, small output files; `build-wasm-tarball` leaves its temp directory behind
  - `javascript/packaging_tests/run.mjs` (`npm run packaging-tests`): the most disk-heavy script here; 16 scenarios in sequence, each with two `npm install` runs in a fresh temp directory (webpack, vite, wrangler), and browser scenarios start headless Chromium; directories are removed on success, left behind on failure; name one scenario to limit it
  - `rust/automerge-wasm`: `npm run release` cleans and rebuilds four targets one after another
  - `scripts/ci/run`: runs everything above except the benchmarks, plus all Rust tests, docs, clippy and a CMake build; `scripts/ci/lint` touches every `.rs` file, which forces a rebuild
  - `.github/workflows/*`: run on GitHub, not locally

## Verdict
- the fork's own code (`verus/`, the sync patch) is safe to run locally; CPU/RAM bound only
- nothing found writes in an unbounded loop; the disk cost is build output and `npm install`
- on a shared machine do not run `scripts/ci/run`, `packaging-tests`, or `--tier slow`/`all` without a CPU/RAM limit; build only `-p automerge` and cap `cargo -j`
- not checked: actual run times, RAM peaks and disk use (nothing was run), and the source of third-party npm and cargo packages
