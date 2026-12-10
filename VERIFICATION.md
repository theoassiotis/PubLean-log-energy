# Verification

Use Python 3.11 or later for the source checks:

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

The Python command checks the file inventory, hashes, exact Lean token contracts,
complete local import closure, dependency pins, five challenge signatures and
placement of intentional proof placeholders. It performs no compilation.
The shell entry points perform the build and compiled verification.

The ordinary target is `LogEnergyPilot`. Its root imports all 106 project modules
and excludes the Challenge. Comparator modules are registered only in a disposable
Lake configuration. The Challenge imports the two model modules and Mathlib's
probability-measure infrastructure. The models import the common extended-energy
definitions. The right-limit filter and collision functional are specified
directly in both checking modules. These are the trusted statement definitions.

`scripts/verify-comparator.sh` checks a content-hashed snapshot in a clean isolated
directory, with exact dependency revisions. It builds the Lean 4.24-compatible
Comparator, lean4export and lean4checker, and applies the supplied command-boundary
patch. The container runs as a non-root user, without network access, with
read-only source and tools. Its temporary build directory is writable.
On systems without working Landlock the outer Docker container provides isolation.
Linux x86-64, Docker, Git, curl and the pinned Lean binary are required.
The optional `--independent` mode also builds the pinned Nanoda checker with its
Cargo lockfile and runs it on the same solutions.

Comparator compares the theorem statements and their defining declarations,
checks that solutions use only `propext`, `Classical.choice` and `Quot.sound`,
and replays the exported dependency closure into Lean's kernel.
The separate lean4checker then checks the compiled Solution against its imports.
`verification/Check.lean` consumes all five complete types and prints their
solution axiom closures. The five Challenge placeholders are specifications
outside the production library. The accepted Solution proofs have no placeholders.

[Coverage](CORRESPONDENCE.md) · [Results](VERIFICATION_REPORT.md)

The shell scripts record logs and overall exit statuses under
`.lake/release-verification/`.
