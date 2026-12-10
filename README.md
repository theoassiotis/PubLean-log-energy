# On non-monotonicity of logarithmic energy for random matrices

Lean 4 formalisation of the two counterexamples in arXiv:2607.24170v2.

- **Theorem 1.1.** Semicircular Wigner entries give mean spectral laws with compactly supported bounded densities, second moment one and finite logarithmic energy. The penalised energy strictly increases from dimension one to dimension two, with the stated quantitative gap.
- **Theorem 1.2.** Gaussian regularisation of the specified Bernoulli entry law gives positive real-analytic densities, all moments and Gaussian tails. Mean spectral energies are finite in every positive dimension and noise scale, and the penalised energy strictly increases from dimension two to dimension three for sufficiently small noise.

The library root is `LogEnergyPilot.lean`. The main declarations are
`LogEnergyPilot.Theorem11.theorem_one_one` and
`LogEnergyPilot.Theorem12.theorem_one_two`.

## Build and check

Use the Lean version in `lean-toolchain` and Python 3.11 or later.

```sh
USE_FRO_CACHE=1 lake exe cache get
lake build
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

Comparator verification additionally requires non-root x86-64 Linux, Docker, Git
and curl. The independent option runs Nanoda alongside Lean's kernel.

[Correspondence](CORRESPONDENCE.md) · [Corrections and scope](CORRECTIONS.md) ·
[Verification commands](VERIFICATION.md) · [Verification report](VERIFICATION_REPORT.md) ·
[Dependencies](DEPENDENCIES.md) · [References](REFERENCES.md)

Licensed under Apache License 2.0. [License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
