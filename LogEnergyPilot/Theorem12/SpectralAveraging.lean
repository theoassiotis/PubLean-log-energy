import LogEnergyPilot.Theorem12.ScalarShift
import LogEnergyPilot.Theorem12.GaussianSmoothing
import LogEnergyPilot.Theorem12.MeanMeasures

/-! Expected spectral laws commute with an independent Gaussian scalar shift. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma matrixEmpiricalMeasure_apply_spectrum (n : ℕ+)
    (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) (B : Set ℂ) (hB : MeasurableSet B) :
    matrixEmpiricalMeasure n M B = (n : ℝ≥0∞)⁻¹ *
      ∑ k : Fin (n : ℕ), B.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) ((matrixSpectrum n M).val k) := by
  rw [matrixEmpiricalMeasure, ← matrixSpectrum_roots]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply, Measure.smul_apply, Measure.finset_sum_apply,
    Measure.dirac_apply' _ hB, smul_eq_mul]
  rfl

lemma measurable_matrixEmpiricalMeasure_apply (n : ℕ+) (B : Set ℂ) (hB : MeasurableSet B) :
    Measurable (fun M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ => matrixEmpiricalMeasure n M B) := by
  simp_rw [matrixEmpiricalMeasure_apply_spectrum n _ B hB]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact (measurable_const.indicator hB).comp
    (measurable_matrixSpectrum_coordinate n (fun M => M) measurable_id k)

/-- Mean empirical spectral measure of a law on already normalized matrices. -/
def matrixSpectralLaw (n : ℕ+) (Q : Measure (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ)) : Measure ℂ :=
  (n : ℝ≥0∞)⁻¹ • ∑ k : Fin (n : ℕ), Measure.map (fun M => (matrixSpectrum n M).val k) Q

lemma matrixSpectralLaw_apply (n : ℕ+) (Q : Measure (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ))
    (B : Set ℂ) (hB : MeasurableSet B) :
    matrixSpectralLaw n Q B = ∫⁻ M, matrixEmpiricalMeasure n M B ∂Q := by
  have hcoord (k : Fin (n : ℕ)) := measurable_matrixSpectrum_coordinate n (fun M => M) measurable_id k
  rw [matrixSpectralLaw, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  simp_rw [matrixEmpiricalMeasure_apply_spectrum n _ B hB]
  have hsum : Measurable (fun M => ∑ k : Fin (n : ℕ), B.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
      ((matrixSpectrum n M).val k)) :=
    Finset.measurable_sum _ (fun k _ => (measurable_const.indicator hB).comp (hcoord k))
  rw [lintegral_const_mul _ hsum, lintegral_finset_sum
    (f := fun (k : Fin (n : ℕ)) M => B.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) ((matrixSpectrum n M).val k))
    Finset.univ (fun k _ => (measurable_const.indicator hB).comp (hcoord k))]
  simp_rw [lintegral_indicator_const_comp (hcoord _) hB, one_mul, Measure.map_apply (hcoord _) hB]

instance matrixSpectralLaw_isProbabilityMeasure (n : ℕ+)
    (Q : Measure (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (matrixSpectralLaw n Q) := by
  constructor
  rw [matrixSpectralLaw_apply n Q Set.univ MeasurableSet.univ]
  have hu (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) : matrixEmpiricalMeasure n M Set.univ = 1 := by
    rw [matrixEmpiricalMeasure, Measure.smul_apply, smul_eq_mul,
      sum_dirac_multiset_univ, card_roots_charpoly, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast n.pos.ne') (by simp)
  simp only [hu, lintegral_const, measure_univ, mul_one]

lemma meanMeasure_eq_matrixSpectralLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    ν = matrixSpectralLaw n (Measure.map (normalizedMatrix A n ε) P) := by
  apply Measure.ext
  intro B hB
  rw [matrixSpectralLaw_apply n _ B hB, hν B hB,
    lintegral_map (measurable_matrixEmpiricalMeasure_apply n B hB)
      (measurable_complex_normalizedMatrix A n ε hA)]
  rfl

lemma gaussianSmoothing_apply (μ : Measure ℂ) [IsProbabilityMeasure μ] (r : ℝ)
    (B : Set ℂ) (hB : MeasurableSet B) :
    gaussianSmoothing μ r B = ∫⁻ g, μ ((fun z : ℂ => z + r • g) ⁻¹' B) ∂gaussianMeasure := by
  rw [gaussianSmoothing, Measure.map_apply (by fun_prop) hB,
    Measure.prod_apply_symm ((by fun_prop : Measurable (fun p : ℂ × ℂ => p.1 + r • p.2)) hB)]
  rfl

lemma measurable_matrix_scalar_shift (n : ℕ+) (r : ℝ) :
    Measurable (fun p : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ × ℂ =>
      p.1 + Matrix.scalar (Fin (n : ℕ)) (r • p.2)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h] <;> fun_prop

/-- Spectral averaging is an actual Gaussian convolution, with no root-order assumptions. -/
theorem matrixSpectralLaw_gaussian_shift (n : ℕ+)
    (Q : Measure (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ)) [IsProbabilityMeasure Q] (r : ℝ) :
    matrixSpectralLaw n (Measure.map
      (fun p : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ × ℂ => p.1 + Matrix.scalar (Fin (n : ℕ)) (r • p.2))
      (Q.prod gaussianMeasure)) = gaussianSmoothing (matrixSpectralLaw n Q) r := by
  apply Measure.ext
  intro B hB
  have hm : Measurable (fun p : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ × ℂ =>
      matrixEmpiricalMeasure n (p.1 + Matrix.scalar (Fin (n : ℕ)) (r • p.2)) B) :=
    (measurable_matrixEmpiricalMeasure_apply n B hB).comp (measurable_matrix_scalar_shift n r)
  rw [matrixSpectralLaw_apply n _ B hB, lintegral_map (measurable_matrixEmpiricalMeasure_apply n B hB)
    (measurable_matrix_scalar_shift n r), lintegral_prod_symm _ hm.aemeasurable,
    gaussianSmoothing_apply _ r B hB]
  apply lintegral_congr
  intro g
  have ht : Measurable (fun z : ℂ => z + r • g) := measurable_id.add_const _
  have hpre := ht hB
  rw [matrixSpectralLaw_apply n Q _ hpre]
  apply lintegral_congr
  intro M
  rw [matrixEmpiricalMeasure_add_scalar, Measure.map_apply ht hB]

end LogEnergyPilot.Theorem12
