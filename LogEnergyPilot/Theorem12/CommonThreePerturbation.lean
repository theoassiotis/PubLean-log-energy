import LogEnergyPilot.Theorem12.ThreeRootClusters
import LogEnergyPilot.Theorem12.CollisionTwo

/-! Quantitative clusters on the all-common Bernoulli event.
The nonzero disk center follows the harmless deterministic normalization.
Both disks have radius K_R ε, as required by the logarithmic lower bound. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

def commonTripleEigenvalue : ℂ := 3 * ((-1 / Real.sqrt 255 : ℝ) : ℂ) / (Real.sqrt 3 : ℂ)

def commonTripleCenter (ε : NoiseScale) : ℂ :=
  commonTripleEigenvalue / (Real.sqrt (1 + ε.val ^ 2) : ℂ)

def curriedGinibre (g : (Fin 3 × Fin 3) → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => g (i, j)

def clusterRadiusConstant (R : ℝ) : ℝ := 1 + 27 * ‖clusterBasisInv‖ * ‖clusterBasis‖ * R

def commonThreeMatrix (ε : NoiseScale) (g : (Fin 3 × Fin 3) → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  canonicalNormalizedMatrix 3 ε (commonArray 3, g)

lemma commonTripleEigenvalue_ne_zero : commonTripleEigenvalue ≠ 0 := by
  unfold commonTripleEigenvalue
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')

lemma clusterRadiusConstant_pos (R : ℝ) (hR : 0 ≤ R) : 0 < clusterRadiusConstant R := by
  unfold clusterRadiusConstant
  positivity

lemma canonical_common_three_decomposition (ε : NoiseScale) (g : (Fin 3 × Fin 3) → ℂ) :
    commonThreeMatrix ε g = commonTriple (commonTripleCenter ε) +
      ((ε.val : ℂ) / ((Real.sqrt (1 + ε.val ^ 2) : ℂ) * (Real.sqrt 3 : ℂ))) • curriedGinibre g := by
  ext i j
  simp only [commonThreeMatrix, canonicalNormalizedMatrix, separatedEntries, pairedEntry, commonArray,
    commonTriple, commonTripleCenter, commonTripleEigenvalue, curriedGinibre,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num only [PNat.val_ofNat, Nat.cast_ofNat]
  ring

lemma conjugated_common_three_decomposition (ε : NoiseScale) (g : (Fin 3 × Fin 3) → ℂ) :
    clusterBasisInv * commonThreeMatrix ε g * clusterBasis =
      Matrix.diagonal ![commonTripleCenter ε, 0, 0] +
      ((ε.val : ℂ) / ((Real.sqrt (1 + ε.val ^ 2) : ℂ) * (Real.sqrt 3 : ℂ))) •
        (clusterBasisInv * curriedGinibre g * clusterBasis) := by
  rw [canonical_common_three_decomposition, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, clusterBasis_diagonalizes]

lemma conjugated_common_three_bound (ε : NoiseScale) (R : ℝ) (hR : 0 ≤ R)
    (g : (Fin 3 × Fin 3) → ℂ) (hg : ‖g‖ ≤ R) :
    3 * ‖clusterBasisInv * commonThreeMatrix ε g * clusterBasis -
      Matrix.diagonal ![commonTripleCenter ε, 0, 0]‖ ≤ clusterRadiusConstant R * ε.val := by
  have hs : 1 ≤ Real.sqrt (1 + ε.val ^ 2) := by
    exact Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg ε.val])
  have ht : 1 ≤ Real.sqrt (3 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
  have hden : 1 ≤ Real.sqrt (1 + ε.val ^ 2) * Real.sqrt 3 := by nlinarith only [hs, ht]
  have hscalar : ‖(ε.val : ℂ) / ((Real.sqrt (1 + ε.val ^ 2) : ℂ) * (Real.sqrt 3 : ℂ))‖ ≤ ε.val := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ε.property, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self ε.property.le (by linarith only [hden]))
  have hcurried : ‖curriedGinibre g‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro j
    exact (norm_le_pi_norm g (i, j)).trans hg
  have hconj : ‖clusterBasisInv * curriedGinibre g * clusterBasis‖ ≤
      9 * ‖clusterBasisInv‖ * ‖clusterBasis‖ * R := by
    calc
      _ ≤ 3 * (3 * ‖clusterBasisInv‖ * ‖curriedGinibre g‖) * ‖clusterBasis‖ := by
        have ho := matrix_mul_norm_le 3 (clusterBasisInv * curriedGinibre g) clusterBasis
        have hi := matrix_mul_norm_le 3 clusterBasisInv (curriedGinibre g)
        norm_num only [Nat.cast_ofNat] at ho hi
        exact ho.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 3)) (norm_nonneg _))
      _ = 9 * ‖clusterBasisInv‖ * ‖clusterBasis‖ * ‖curriedGinibre g‖ := by ring
      _ ≤ _ := by gcongr
  rw [conjugated_common_three_decomposition, add_sub_cancel_left, norm_smul]
  calc
    _ ≤ 3 * (ε.val * (9 * ‖clusterBasisInv‖ * ‖clusterBasis‖ * R)) := by gcongr; exact ε.property.le
    _ ≤ clusterRadiusConstant R * ε.val := by
      unfold clusterRadiusConstant
      nlinarith only [ε.property.le]

lemma commonTripleCenter_norm_lower (ε : NoiseScale) (hε : ε.val ≤ 1) :
    ‖commonTripleEigenvalue‖ / 2 ≤ ‖commonTripleCenter ε‖ := by
  have hs : 0 < Real.sqrt (1 + ε.val ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ε.val ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ ε.property.le zero_le_one).mpr hε
  have htwo : Real.sqrt (1 + ε.val ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith only [hsq]⟩
  rw [commonTripleCenter, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hs htwo

/-- Fixed bounded Ginibre noise gives exactly two and one roots in disks of radius K_R ε. -/
theorem canonical_common_three_cluster_masses (ε : NoiseScale) (R : ℝ) (hR : 0 ≤ R)
    (g : (Fin 3 × Fin 3) → ℂ) (hg : ‖g‖ ≤ R) (hε : ε.val ≤ 1)
    (hsmall : 8 * (clusterRadiusConstant R * ε.val) < ‖commonTripleEigenvalue‖) :
    matrixEmpiricalMeasure 3 (commonThreeMatrix ε g)
      (Metric.closedBall 0 (clusterRadiusConstant R * ε.val)) = (2 / 3 : ℝ≥0∞) ∧
    matrixEmpiricalMeasure 3 (commonThreeMatrix ε g)
      (Metric.closedBall (commonTripleCenter ε) (clusterRadiusConstant R * ε.val)) = (1 / 3 : ℝ≥0∞) := by
  have hr : 0 ≤ clusterRadiusConstant R * ε.val := mul_nonneg (clusterRadiusConstant_pos R hR).le ε.property.le
  have hhalf : 4 * (clusterRadiusConstant R * ε.val) < ‖commonTripleEigenvalue‖ / 2 := by
    linarith only [hsmall]
  have hsep := hhalf.trans_le (commonTripleCenter_norm_lower ε hε)
  have h := diagonal_three_cluster_masses
    (clusterBasisInv * commonThreeMatrix ε g * clusterBasis)
    (commonTripleCenter ε) _ hr (conjugated_common_three_bound ε R hR g hg) hsep
  simpa only [matrixEmpiricalMeasure, PNat.val_ofNat, clusterBasis_charpoly] using h

end LogEnergyPilot.Theorem12
