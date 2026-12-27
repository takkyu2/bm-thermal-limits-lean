# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Final verification log](verification/final.log) ·
[Clean build log](verification/final-build.log) ·
[Isolated islands log](verification/isolated.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the complete `x86_64` Linux verification executed on
2026-12-27 UTC (`12:56:10` to `13:06:11` UTC for the full 15-theorem package,
and `12:49:32` UTC for the isolated 6-theorem open-box replay), together with
the post-packaging integrity checks and `PalomarSubmission` static validation
on this standalone repository.

## Observed timings and resource usage (x86_64 Linux)

Starting from a clean checkout with only the 9 pinned public dependencies and
their Mathlib v4.36.0 cache restored (zero pre-existing project build
artifacts), the single-pass verification script
[`VERIFY_JOBS=2 bash scripts/verify.sh`](../scripts/verify.sh) completed in
**596 seconds** (`601 seconds` including dependency copy and setup) with exit
status `0`, zero build errors, and zero warnings. All raw outputs are preserved
in [final.log](verification/final.log) and
[final-build.log](verification/final-build.log).

| Stage | Elapsed time (s) | Largest child max RSS (KiB) | Sampled tree peak RSS (KiB) | Outcome |
| --- | ---: | ---: | ---: | --- |
| Clean build (`Solution` and `Challenge`) | 376.87 | 2,909,024 | 3,927,280 | 18,555 jobs; 152 project modules built, 0 errors, 0 warnings |
| Static source & metadata audit | 0.26 | 104,900 | 448 | 153 `module` Lean files, 15 matched slots, 0 forbidden primitives |
| Pinned dependency audit | 0.26 | 88,368 | 188 | 9 pinned packages clean; `Challenge` `trust_level: high` |
| Exact finite-basis check (`scripts/finite.py`) | 0.02 | 13,180 | 236 | 32 states, 64 flips, bad–good bond energies $\lbrace -3, -1, 1, 3 \rbrace$ |
| Axiom check (`Axioms.lean`) | 2.32 | 3,723,392 | 4,541,764 | 15 `#check` targets and 158 `#print axioms` declarations passed |
| Lake Comparator total (`scripts/compare.sh`) | 215.67 | 1,150,252 | 7,315,232 | Export, comparison, axiom scan, and dual-kernel replay passed |
| &nbsp;&nbsp;of which `leanexport` | 36.03 | — | 7,200,672 | Exported `Challenge` and `Solution` closures |
| &nbsp;&nbsp;of which `con-ron --jobs=2 --verified` | 16.01 | — | 496,268 | `con-ron: accepted 71151 declarations (--verified)` |
| &nbsp;&nbsp;of which Lean default kernel (`leanchecker`) | 134.09 | — | 1,231,356 | `Lean default kernel accepts the solution` / `Your solution is okay!` |
| **Total single-pass verification** | **596** | — | **7,315,232 (~6.98 GiB)** | **Passed (`2026-12-27T13:06:11Z`; 601 s with setup)** |

In [`scripts/measure.py`](../scripts/measure.py), `largest_child_maxrss_KiB`
records Linux `getrusage(RUSAGE_CHILDREN)` peak RSS while
`sampled_tree_rss_KiB` sums descendant RSS at ~1-second intervals (shared pages
are counted per process, and brief sub-second peaks can lie between samples).
The observed peak tree RSS (~6.98 GiB) and wall time (9.9 min total; comparator
3.6 min, `con-ron` 16.01 s) lie well within Palomar's default
`palomar-namespace-16x32-v1` runner limits (31.4 GiB RAM, 350-minute job
budget, 60-minute initial `con-ron` cap).

### Independent isolated replay of the open-box theorems

[`scripts/verify-islands.sh`](../scripts/verify-islands.sh) uses
[`scripts/islands.py`](../scripts/islands.py) to extract the six open-box
targets (`Thermal.bright` through `Thermal.theorem_islands`) and their 17
`Thermal/` modules into a disposable standalone directory containing none of
the periodic dimer definitions or proofs. As recorded in
[isolated.log](verification/isolated.log) (`2026-12-27T12:49:32Z`), the
extracted 18-module solution (`Challenge.lean` at 303 lines / 13,172 bytes;
29 inputs with SHA-256 `117c903d1f3b80a95683d62aa6f5073a109c2302f87e592741d5d0109e5eb561`)
passed clean build (`53.85 s`, peak tree RSS `3,903,456` KiB), 6-target axiom
audit, and dual-kernel Lake Comparator replay (`117.30 s`, peak tree RSS
`7,054,980` KiB, `con-ron` accepting `44,942` declarations in `8.01 s` and
Lean's default kernel accepting in `63.05 s`; total `196 s`).

## Scope of verification

1. **Independent specification and proof isolation.**
   [`Challenge.lean`](../Challenge.lean) imports only `Mathlib` and shares its
   public definition preamble verbatim with
   [`Thermal/Statement.lean`](../Thermal/Statement.lean). Each of the 15 named
   theorems in `Challenge.lean` uses a private postulate `private axiom spec_*`
   of exact target type on the specification side only.
   [`Solution.lean`](../Solution.lean) and its 150 imported modules under
   [`Thermal/`](../Thermal/) never import `Challenge.lean`, contain zero
   `sorry`, `native_decide`, or extra axioms, and prove all 15 targets
   concretely.
2. **Axiom whitelist audit.**
   [`Axioms.lean`](../Axioms.lean) executes `#check` on all 15 comparison
   targets and `#print axioms` on 158 declarations (all 15 public targets plus
   143 key intermediate lemmas). Every declaration depends exclusively on
   `propext`, `Classical.choice`, and `Quot.sound` (axiom output SHA-256
   `fe559a4114384eb422b033f916c026d63212f81b72f757ec675f77e0b1b5ac99`).
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels` (as
   required for Palomar submission), verifies the `con-ron` binary SHA-256,
   writes a temporary configuration enabling `con-ron --jobs=2 --verified`, and
   runs `lake comparator` inside Linux `bubblewrap` namespaces
   (`scripts/bwrap-threads.sh` restores deterministic single-thread and
   hash-seed environment variables after `--clearenv`). Both `con-ron` (71,151
   exported declarations) and Lean's default kernel accepted the identical
   exported solution.
4. **Independent exact finite-basis checks.**
   [`scripts/finite.py`](../scripts/finite.py) (standard library only, zero
   floating point, zero randomness, lying outside `comparator.json`) exhaustively
   enumerates all 32 physical 5-bit edge states (16 good, 16 frozen), checks
   all 64 good-edge logical flips with their exact integer Peierls exponents,
   and verifies that all bad–good nearest-neighbor bond energies equal
   $\lbrace -3, -1, 1, 3 \rbrace$ (matching [finite.out](verification/finite.out)
   verbatim).

## Post-verification standalone packaging and fingerprints

After the 2026-12-27 Linux verification run (whose 168-input digest recorded in
[final.log](verification/final.log) was
`fe46d9e7a81d35cf8da9c579c5d36000abcc99efe8a695bc7c8a316a3d5d9c4f`), standalone
packaging updated only English documentation, Palomar v0.4 metadata
(`README.md`, `formalization.yaml`, `CITATION.cff`, `docs/`,
`.github/workflows/palomar-preflight.yml`, `scripts/check.py`, plus provenance
comment headers in `scripts/audit.py`, `scripts/verify.sh`, and
`scripts/finite.py`), and docstring comments in three `.lean` files
(`Challenge.lean`, `Solution.lean`, and `Thermal/Statement.lean`) removing
internal draft equation labels `(D2)` / `(D3)` and clarifying one summary
docstring. **Every non-comment Lean token across all 153 `.lean` files is
byte-for-byte identical to the VM-verified build**, verified by the
comment-stripped SHA-256 digest checked in [`scripts/check.py`](../scripts/check.py).

| Item | Checked value |
| --- | --- |
| Verification host (VM run) | `x86_64` Linux, Bash, Python `3.12.3`, `bubblewrap 0.12.0` |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| `con-ron` (Linux VM run) | `v4.37.0-rc2`, SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| VM pre-packaging inputs (168 files) | `fe46d9e7a81d35cf8da9c579c5d36000abcc99efe8a695bc7c8a316a3d5d9c4f` |
| Pre-packaging raw Lean SHA-256 (153 files) | `dd93b403861ed6a36f3d54761a998ee2fc3d47947ce666009119621a0a359151` |
| **Non-comment Lean SHA-256 (153 files, invariant)** | `7750b8d75794f9095de43a58bf72df0a09c865bdc377dd752efab4e514ce5de9` |
| Current Lean SHA-256 (153 files) | `5dac0de1d0424098fc877ca88be56f7cdb8fbdfd5eca107efd92dac0b9a427e3` |
| Current Inputs SHA-256 (171 files) | `ddbb48ffd382bfae7e768d190e0bab86f2967959997706fb8eb316ed7cf686cb` |
| Lean source inventory | 153 `module` files, 15,654 physical lines; longest `Challenge.lean` (678 lines, 30,943 bytes) |

## PalomarSubmission static checks

Against a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran
`load_formalization_metadata`, `normalized_provenance`, live ORCID record
validation (`2026-12-27T13:35:34Z`), `load_comparator_config`,
`repository_license_file`, `supported_toolchain`, `manifest_packages`, and
`inspect_lean_sources`. As recorded in
[registry.log](verification/registry.log), all static checks passed (`v0.4`,
`original`, `substantive-development`, 15 targets, 3 standard axioms, no
`external_kernels`, verbatim Apache-2.0 `LICENSE`, 9 pinned packages, 153
`module` Lean files, `Challenge.lean` at 678 lines / 30,943 bytes with sole
import `Mathlib`).

## Reproducing from a fresh checkout

Offline manifest, metadata, non-comment digest, and finite-basis checks (no
Lean installation required):

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full Linux single-pass build, audit, and dual-kernel comparator replay (with
`elan`, Lean 4.36.0, `/opt/palomar/bin/con-ron`, `/opt/palomar/bin/bwrap`, and
`PalomarSubmission` installed):

```sh
set -euo pipefail
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 GIT_OPTIONAL_LOCKS=0
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p .lake
export TMPDIR="$PWD/.lake"
lake exe cache get
timeout --kill-after=30s 3600s env VERIFY_JOBS=2 bash scripts/verify.sh
```

To replay only the six open-box static-island theorems independently after
restoring dependencies:

```sh
timeout --kill-after=30s 3600s bash scripts/verify-islands.sh
```

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1` (requiring
the repository to be public).

## Limitations of local verification

The timings and peak memory above were observed on a dedicated `x86_64` Linux
verification host rather than Palomar's hosted CI runner. Hosted GitHub Actions
execution, advisory `nanoda` replay, Palomar Registry acceptance, and
independent peer review lie outside this local verification record.
