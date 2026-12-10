import LogEnergyPilot.Theorem11.SpectralMoments

/-! Mean spectral measures: laws, integrability and the exact unit second moment. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma meanMeasure_eq_average_maps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (n : ℕ+)
    (hEig : ∀ k, Measurable (eigenvalue W n k)) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    ρ = (n : ℝ≥0∞)⁻¹ • ∑ k : Fin (n : ℕ), Measure.map (eigenvalue W n k) P := by
  apply Measure.ext
  intro B hB
  rw [hρ B hB, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  simp_rw [empiricalMeasure_apply W n _ B hB]
  have hsum : Measurable (fun ω => ∑ k : Fin (n : ℕ),
      B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (eigenvalue W n k ω)) :=
    Finset.measurable_sum _ (fun k _ => (measurable_const.indicator hB).comp (hEig k))
  rw [lintegral_const_mul _ hsum,
    lintegral_finset_sum (f := fun (k : Fin (n : ℕ)) (ω : Ω) =>
      B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (eigenvalue W n k ω))
      Finset.univ (fun k _ => (measurable_const.indicator hB).comp (hEig k))]
  simp_rw [lintegral_indicator_const_comp (hEig _) hB, one_mul, Measure.map_apply (hEig _) hB]

lemma integrable_meanMeasure_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure)
    (n : ℕ+) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P)
    (k : ℕ) : Integrable (fun x : ℝ => x ^ k) ρ := by
  letI := meanMeasure_isProbabilityMeasure P W n ρ hρ
  obtain ⟨K, hK, hnull⟩ := meanMeasure_compact_support P W hW hlaw n ρ hρ
  have hi : IntegrableOn (fun x : ℝ => x ^ k) K ρ :=
    (continuous_pow k).continuousOn.integrableOn_compact hK
  have hae : ∀ᵐ x ∂ρ, x ∈ K := by rw [ae_iff]; exact hnull
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi

lemma integrable_eigenvalue_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure)
    (n : ℕ+) (hEig : ∀ k, Measurable (eigenvalue W n k)) (k : Fin (n : ℕ)) :
    Integrable (fun ω => (eigenvalue W n k ω) ^ 2) P := by
  apply (integrable_const ((2 * (n : ℝ)) ^ 2)).mono'
    (((continuous_pow 2).measurable.comp (hEig k)).aestronglyMeasurable)
  filter_upwards [ae_eigenvalue_mem P W hW hlaw n] with ω hω
  change ‖(eigenvalue W n k ω) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hω k)) 2

lemma meanMeasure_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure)
    (n : ℕ+) (hEig : ∀ k, Measurable (eigenvalue W n k)) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    (∫ x : ℝ, x ^ 2 ∂ρ) = 1 := by
  have hi (k : Fin (n : ℕ)) : Integrable (fun x : ℝ => x ^ 2)
      (Measure.map (eigenvalue W n k) P) := by
    apply (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (hEig k).aemeasurable).mpr
    exact integrable_eigenvalue_sq P W hW hlaw n hEig k
  rw [meanMeasure_eq_average_maps P W n hEig ρ hρ, integral_smul_measure,
    integral_finset_sum_measure (fun k _ => hi k)]
  simp_rw [integral_map (hEig _).aemeasurable (continuous_pow 2).aestronglyMeasurable]
  rw [← integral_finset_sum _ (fun k _ => integrable_eigenvalue_sq P W hW hlaw n hEig k)]
  have htrace (ω : Ω) : (∑ k : Fin (n : ℕ), (eigenvalue W n k ω) ^ 2) =
      (normalizedMatrix W n ω * normalizedMatrix W n ω).trace :=
    (trace_sq_eq_sum_eigenvalues_sq (normalizedMatrix_isHermitian W n ω)).symm
  simp_rw [htrace]
  rw [integral_normalized_trace_sq P W hW hlaw n]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  exact inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0)

end LogEnergyPilot.Theorem11
