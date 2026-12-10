import LogEnergyPilot.Theorem12.SpectralMomentBounds
import LogEnergyPilot.Theorem12.EntryProperties

/-! Finite second moments of the expected spectral laws from the entry laws.
The coarse bound n³ is uniform in ε and sufficient for the energy asymptotics. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma meanMeasure_second_moment_le_of_entry_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hi : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Integrable (fun ω => ‖A n ε ω ij.1 ij.2‖ ^ 2) P)
    (hbound : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), (∫ ω, ‖A n ε ω ij.1 ij.2‖ ^ 2 ∂P) ≤ 1)
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂ν) ≤ (n : ℝ) ^ 3 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hiM (ij : Fin (n : ℕ) × Fin (n : ℕ)) :
      Integrable (fun ω => ‖normalizedMatrix A n ε ω ij.1 ij.2‖ ^ 2) P := by
    simp only [normalizedMatrix, norm_div, div_pow]
    exact (hi ij).div_const _
  have hM2 (ij : Fin (n : ℕ) × Fin (n : ℕ)) :
      (∫ ω, ‖normalizedMatrix A n ε ω ij.1 ij.2‖ ^ 2 ∂P) ≤ 1 / (n : ℝ) := by
    simp only [normalizedMatrix, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hn.le]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hbound ij) hn.le
  have hM := measurable_complex_normalizedMatrix A n ε hA
  have hcoord (k : Fin (n : ℕ)) := measurable_matrixSpectrum_coordinate n (normalizedMatrix A n ε) hM k
  have hispec (k : Fin (n : ℕ)) := integrable_matrixSpectrum_norm_sq P n (normalizedMatrix A n ε) hM hiM k
  have hibound : Integrable (fun ω => (n : ℝ) ^ 2 *
      ∑ ij : Fin (n : ℕ) × Fin (n : ℕ), ‖normalizedMatrix A n ε ω ij.1 ij.2‖ ^ 2) P :=
    (integrable_finset_sum Finset.univ (fun ij _ => hiM ij)).const_mul _
  have hspecbound (k : Fin (n : ℕ)) :
      (∫ ω, ‖(matrixSpectrum n (normalizedMatrix A n ε ω)).val k‖ ^ 2 ∂P) ≤ (n : ℝ) ^ 3 := by
    calc
      _ ≤ ∫ ω, (n : ℝ) ^ 2 *
          ∑ ij : Fin (n : ℕ) × Fin (n : ℕ), ‖normalizedMatrix A n ε ω ij.1 ij.2‖ ^ 2 ∂P :=
        integral_mono (hispec k) hibound (fun ω => matrixSpectrum_norm_sq_le n _ k)
      _ = (n : ℝ) ^ 2 * ∑ ij : Fin (n : ℕ) × Fin (n : ℕ),
          ∫ ω, ‖normalizedMatrix A n ε ω ij.1 ij.2‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_finset_sum _ (fun ij _ => hiM ij)]
      _ ≤ (n : ℝ) ^ 2 * ∑ _ij : Fin (n : ℕ) × Fin (n : ℕ), (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ij _ => hM2 ij)) (sq_nonneg _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        field_simp
  have himap (k : Fin (n : ℕ)) : Integrable (fun z : ℂ => ‖z‖ ^ 2)
      (Measure.map (fun ω => (matrixSpectrum n (normalizedMatrix A n ε ω)).val k) P) := by
    rw [integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable (hcoord k).aemeasurable]
    exact hispec k
  rw [meanMeasure_eq_average_maps P A n ε hA ν hν, integral_smul_measure,
    integral_finset_sum_measure (fun k _ => himap k)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [integral_map (hcoord _).aemeasurable (continuous_norm.pow 2).aestronglyMeasurable]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin (n : ℕ), (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hspecbound k)) (inv_nonneg.mpr hn.le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

/-- Spectral moment integrability and a noise-uniform bound, with source premises only. -/
theorem meanMeasure_moments_of_entry_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hlA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) ν ∧ (∫ z : ℂ, ‖z‖ ^ 2 ∂ν) ≤ (n : ℝ) ^ 3 := by
  have hY := regularizedEntry_measurable X G hX hG ε
  have hiY := integrable_regularizedEntry_norm_pow P X G hX hG hind hlX hlG ε 2
  have hi (ij : Fin (n : ℕ) × Fin (n : ℕ)) : Integrable (fun ω => ‖A n ε ω ij.1 ij.2‖ ^ 2) P := by
    have hmap : Integrable (fun z : ℂ => ‖z‖ ^ 2)
        (Measure.map (fun ω => A n ε ω ij.1 ij.2) P) := by
      rw [hlA ij, integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable hY.aemeasurable]
      exact hiY
    exact hmap.comp_measurable (hA ij)
  have hbound (ij : Fin (n : ℕ) × Fin (n : ℕ)) :
      (∫ ω, ‖A n ε ω ij.1 ij.2‖ ^ 2 ∂P) ≤ 1 := by
    rw [← integral_map (hA ij).aemeasurable (continuous_norm.pow 2).aestronglyMeasurable,
      hlA ij, integral_map hY.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable,
      integral_regularizedEntry_norm_sq P X G hX hG hind hlX hlG ε]
  exact ⟨meanMeasure_integrable_norm_sq P A n ε hA hi ν hν,
    meanMeasure_second_moment_le_of_entry_moments P A n ε hA hi hbound ν hν⟩

end LogEnergyPilot.Theorem12
