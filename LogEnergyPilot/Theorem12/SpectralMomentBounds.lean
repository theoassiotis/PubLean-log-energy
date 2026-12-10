import LogEnergyPilot.Theorem12.MeanMeasures
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Coarse spectral second-moment bounds sufficient for finiteness.
No Hermitian structure or Schur bound is assumed. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma charpoly_root_norm_le_sum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : M.charpoly.IsRoot z) : ‖z‖ ≤ ∑ ij : Fin n × Fin n, ‖M ij.1 ij.2‖ := by
  have heig : Module.End.HasEigenvalue M.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hz
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  calc
    ‖z‖ = ‖(z - M k k) + M k k‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - M k k‖ + ‖M k k‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.erase k, ‖M k j‖) + ‖M k k‖ := add_le_add_right hk _
    _ = ∑ j, ‖M k j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ k)
    _ ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ k)
    _ = _ := (Fintype.sum_prod_type (fun ij : Fin n × Fin n => ‖M ij.1 ij.2‖)).symm

lemma matrixSpectrum_norm_sq_le (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ‖(matrixSpectrum n M).val k‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ ij : Fin n × Fin n, ‖M ij.1 ij.2‖ ^ 2 := by
  have hmem : (matrixSpectrum n M).val k ∈ M.charpoly.roots := by
    rw [← matrixSpectrum_roots]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have hz := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hmem
  have hnorm := charpoly_root_norm_le_sum n M _ hz
  have hsum : 0 ≤ ∑ ij : Fin n × Fin n, ‖M ij.1 ij.2‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ ≤ (∑ ij : Fin n × Fin n, ‖M ij.1 ij.2‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hsum).mpr hnorm
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n × Fin n => (1 : ℝ)) (fun ij => ‖M ij.1 ij.2‖)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, pow_two] using h

lemma integrable_matrixSpectrum_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (M : Ω → Matrix (Fin n) (Fin n) ℂ) (hM : Measurable M)
    (hi : ∀ ij : Fin n × Fin n, Integrable (fun ω => ‖M ω ij.1 ij.2‖ ^ 2) P) (k : Fin n) :
    Integrable (fun ω => ‖(matrixSpectrum n (M ω)).val k‖ ^ 2) P := by
  have hsum : Integrable (fun ω => (n : ℝ) ^ 2 *
      ∑ ij : Fin n × Fin n, ‖M ω ij.1 ij.2‖ ^ 2) P :=
    (integrable_finset_sum Finset.univ (fun ij _ => hi ij)).const_mul _
  apply hsum.mono' (((measurable_matrixSpectrum_coordinate n M hM k).norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact matrixSpectrum_norm_sq_le n (M ω) k

lemma meanMeasure_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hi : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Integrable (fun ω => ‖A n ε ω ij.1 ij.2‖ ^ 2) P)
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) ν := by
  have hiM (ij : Fin (n : ℕ) × Fin (n : ℕ)) :
      Integrable (fun ω => ‖normalizedMatrix A n ε ω ij.1 ij.2‖ ^ 2) P := by
    simp only [normalizedMatrix, norm_div, div_pow]
    exact (hi ij).div_const _
  have hcoord (k : Fin (n : ℕ)) := measurable_matrixSpectrum_coordinate n (normalizedMatrix A n ε)
    (measurable_complex_normalizedMatrix A n ε hA) k
  have hispec (k : Fin (n : ℕ)) : Integrable (fun z : ℂ => ‖z‖ ^ 2)
      (Measure.map (fun ω => (matrixSpectrum n (normalizedMatrix A n ε ω)).val k) P) := by
    rw [integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable (hcoord k).aemeasurable]
    exact integrable_matrixSpectrum_norm_sq P n (normalizedMatrix A n ε)
      (measurable_complex_normalizedMatrix A n ε hA) hiM k
  rw [meanMeasure_eq_average_maps P A n ε hA ν hν]
  exact (integrable_finset_sum_measure.mpr (fun k _ => hispec k)).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.pos.ne'))

end LogEnergyPilot.Theorem12
