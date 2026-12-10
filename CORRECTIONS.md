# Corrections, alternative proofs and scope

No printed mathematical error was identified in the compared main statements
of arXiv:2607.24170v2. The following entries distinguish equivalent formulations,
alternative estimates and limits of formalised scope.

| Identifier | Paper location and printed formulation | Lean formulation and justification | Effect |
| --- | --- | --- | --- |
| LE-01 | Lemma 2.2 uses open disks. | `Theorem12.logarithmic_energy_disjoint_openDisks_lower` uses exactly these disks, including tangency. The closed-ball variant in `DiskEnergyLower.lean` is also retained. Both follow from the disjoint-set positive-kernel bound and I₋≤m₂. | Exact source lemma is available. |
| LE-02 | §2, (5) includes a centered variance identity. | `negativeEnergy_le` directly proves I₋≤m₂ using a pointwise quadratic estimate. The intermediate variance identity is outside this result. | Same finite-energy consequence. |
| LE-03 | §2 planar local integral is π/2; the proof of Lemma 2.1 uses πC/2. | The planar estimates use sufficient constants 4M and 4C via a rectangle bound. The additive constant vanishes after division by log(1/ε). | Same finiteness and limsup conclusions. |
| LE-04 | §3 gives support radius 2√n and an explicit eigenvalue density bound. | Compact support is obtained with radius 2n; density boundedness uses a compact translation estimate with an existential finite constant. | All conclusions of Theorem 1.1 hold. |
| LE-05 | §4, (10) gives spectral second moment ≤1. | `meanMeasure_moments_of_entry_laws` gives ≤n³ uniformly in noise, by a coarser root bound. For fixed n this term vanishes on the logarithmic scale. | Theorem 1.2 holds; (10)'s sharper estimate is outside the formalised scope. |
| LE-06 | §4.2 uses fixed cluster centers and an operator-norm perturbation constant. | Coordinate norms, an explicit diagonalizing basis and a moving center λ★/√(1+ε²) give clusters of radius O(ε). The trace identity counts their multiplicities. | Same asymptotic comparison; the printed finite-noise constants are outside the exported bound. |
| LE-07 | (13) first states liminf≥(5/9)q¹⁸≥595/1152. | The exported eventual lower-bound interface gives every coefficient strictly below 595/1152. The sharper prefactor occurs internally in the finite-radius bound and limit argument. | The numerical separation needed for Theorem 1.2 is proved. |
| LE-08 | Lemma 2.1 assumes uniformly bounded second moments. | The signed-energy limsup needs only finite second moment at each scale; the positive-energy bound needs no moment hypothesis. Uniform bounds imply these assumptions. | Stronger lemma under weaker hypotheses. |

The general circular equilibrium assertions, full global equilibrium uniqueness,
the parameter range p<1/216, and the sharper intermediate estimates are not
advertised as complete formalised results. [Full correspondence](CORRESPONDENCE.md)
