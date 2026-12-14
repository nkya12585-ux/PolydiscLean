# PolydiscLean

Lean formalization accompanying *Composition operators and holomorphic Carleson measures on the polydisc*.

The project covers boundedness, compactness and essential norms of composition operators, the separation of holomorphic and Poisson tests, and strong and weak Schatten classes. See the [theorem index](FINAL_MAP.md) for the correspondence with the manuscript and [scope notes](PROOF_GAPS.md) for the precise models and differences in proof strategy.

## Reproduce the verification

Install Git and [elan](https://github.com/leanprover/elan). Use a short writable path, especially on Windows. Run the commands from the directory containing `lakefile.toml`. The first run needs network access and space for Lean, Mathlib and compiled dependencies.

The project pins **Lean 4.36.0** in [lean-toolchain](lean-toolchain) and **Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842** in [lakefile.toml](lakefile.toml). Keep [lake-manifest.json](lake-manifest.json) under version control to reproduce the dependency graph. No pre-existing project build or machine-specific package directory is required.

### Automated check on Linux, macOS or Windows

With [PowerShell 7.3 or later](https://github.com/PowerShell/PowerShell) on the path, run

```sh
pwsh -NoProfile -File ./Verify.ps1 -FetchCache
```

This fetches the Mathlib cache for the imported modules and their dependencies, builds the library, checks the main entry point, runs the declaration audit and validates the logs. On subsequent runs with dependencies available locally, omit `-FetchCache`. The script sets `LEAN_NUM_THREADS=1`. A clean single-threaded build can take several hours.

### Manual build with a POSIX shell

```sh
set -eu
export LEAN_NUM_THREADS=1
lean --version
lake exe cache get
lake build > build.log 2>&1
lake env lean PolydiscLean/MainTheorems.lean > main.log 2>&1
lake env lean MainAudit.lean > audit.log 2>&1
tail -n 1 build.log
```

The manual commands use the full Mathlib cache and produce the raw audit. For the same policy checks as the verification script, run `pwsh -NoProfile -File ./Report.ps1` afterwards. On a failed command, inspect the corresponding log. If the build runs out of space, check the toolchain and cache directories as well as the project directory.

## Read the proofs

- [MainTheorems.lean](PolydiscLean/MainTheorems.lean) imports the main results. In a Lean file in this project use `import PolydiscLean`.
- [TheoremTailComplete](PolydiscLean/TheoremTailComplete.lean) and [TheoremTwo](PolydiscLean/TheoremTwo.lean) give essential norm and bidisc results.
- [TheoremOpen](PolydiscLean/TheoremOpen.lean) constructs the separating example.
- [TheoremSch](PolydiscLean/TheoremSch.lean) and [TheoremSchComp](PolydiscLean/TheoremSchComp.lean) give the Schatten criteria for embeddings and composition operators.

## Trust and audit

The project assumes two external results stated in [External.lean](PolydiscLean/External.lean). They are Pau's one-dimensional area estimate at zero and the finite-family case of the Deleaval–Kriegler inequality on the real line. The other permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[MainAudit.lean](MainAudit.lean) lists 1,554 declarations, including the two assumptions. [Report.ps1](Report.ps1) compares this list with [Audit/AxiomCheck.lean](Audit/AxiomCheck.lean), checks the source files and dependency output, and regenerates the [declaration report](FORMALIZATION_REPORT.md).

[lean-ci.yml.example](lean-ci.yml.example) is an optional GitHub Actions template. To enable it, copy it to `.github/workflows/lean.yml` in a commit with workflow permissions. The checked-in report records a local audit.

## Citation

When using the formalization, please cite the accompanying manuscript and include the commit hash of the version you checked. See [CITATION.cff](CITATION.cff).

> *Composition operators and holomorphic Carleson measures on the polydisc*. Manuscript.


