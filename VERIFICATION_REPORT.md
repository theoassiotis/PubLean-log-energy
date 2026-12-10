# Verification report

This report describes mathematical source snapshot
`022a6eb7da8db576a0c8b1c775eb2bba5272c4b777e3b4a3266c17249315fb72` and the five checked statements in
[verification/statements.json](verification/statements.json).
The paper is arXiv:2607.24170v2. [Correspondence](CORRESPONDENCE.md)

## Historical verification · 3–5 December 2026

The statement comparison found that both principal theorem statements agree
with the paper. The standalone open-disk interface for Lemma 2.2 was supplied
explicitly, including tangent disks and infinite positive energy.
The full scope and proof-route differences are in [CORRECTIONS.md](CORRECTIONS.md).

The 5 December isolated verification checked the five Challenge/Solution
statements, their reachable definitions, and their axiom dependencies using
Comparator. Lean's kernel and Nanoda each accepted the solution closure.
The separate lean4checker command exited 0. The ordinary build exited 0
with 2,996 jobs. The production proof-placeholder policy also passed.
The historical checker versions and their sandbox entry points are pinned in
`scripts/verify-comparator.sh`.

| Historical outcome | Exit status |
| --- | --- |
| Comparator statement and axiom comparison, Lean kernel replay | 0 |
| NDJSON-compatible Nanoda and Lean kernel verification | 0 |
| Separate lean4checker | 0 |
| Ordinary library build | 0 |
| Production placeholder and interface policy | 0 |
| Initial Landrun launcher, before command-boundary patch | 1 |
| Nanoda 0.3.2, incompatible export parser | 1 |

The initial launcher misinterpreted theorem names as module names. The supplied
patch preserves the export separator. Nanoda 0.3.2 rejected NDJSON format 3.1
before checking proofs; the compatible pinned revision accepted it.
[Launcher failure excerpt](verification/evidence/launcher-failure.txt) ·
[Default verdict excerpt](verification/evidence/default-verdict.txt) ·
[Independent verdict excerpt](verification/evidence/independent-verdict.txt)

## Source binding and preparation checks · 6 December 2026

All 106 production Lean modules and both checking modules preserve executable
tokens and non-comment line layout from the historically checked sources.
Only comments were edited. The model formulas, theorem and solution signatures,
proof terms, Comparator configuration, Lean toolchain, Lake configuration and all
public dependency revisions match those inputs.
[Binding record](verification/evidence/source-binding.json)

The lightweight inventory, token, dependency, import-closure, signature and
placeholder checks passed. File checksums are in `verification/files.sha256`.
Local documentation links and shell syntax were checked. No build, Comparator
run or kernel replay was performed on this packaged snapshot. The historical
results apply through the source binding above.

Evidence files contain selected build and verifier verdict lines. The selection
retains the earlier parser and launcher failures. Original evidence and excerpt
SHA-256 hashes are recorded in
[archival-hashes.json](verification/evidence/archival-hashes.json).
