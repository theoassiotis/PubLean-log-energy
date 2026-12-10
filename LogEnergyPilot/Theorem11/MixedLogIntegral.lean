import LogEnergyPilot.Theorem11.LogIntegral

/-! Absolute convergence of mixed logarithmic integrals. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma integrable_real_log_of_parts (τ : Measure (ℝ × ℝ))
    (hp : (∫⁻ p, (logKernel p).toENNReal ∂τ) < ⊤)
    (hn : (∫⁻ p, (-logKernel p).toENNReal ∂τ) < ⊤) :
    Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) τ := by
  have hip := integrable_toReal_of_lintegral_ne_top measurable_positiveKernel.aemeasurable hp.ne
  have hin := integrable_toReal_of_lintegral_ne_top measurable_negativeKernel.aemeasurable hn.ne
  apply (hip.sub hin).congr
  filter_upwards [ae_lt_top measurable_positiveKernel hp.ne] with p hfinite
  have hne : p.1 ≠ p.2 := by
    intro heq
    have hk : (logKernel p).toENNReal = ⊤ := by
      obtain ⟨x, y⟩ := p
      dsimp at heq
      subst y
      rw [logKernel_diagonal, EReal.toENNReal_top]
    exact hfinite.ne hk
  rw [Pi.sub_apply, positiveKernel_eq_of_ne_diagonal hne, negativeKernel_eq]
  by_cases h : 0 ≤ Real.log (p.1 - p.2)
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), ENNReal.toReal_zero,
      ENNReal.toReal_ofReal h]
    ring
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (by linarith only [le_of_not_ge h] : 0 ≤ -Real.log (p.1 - p.2))]
    ring

lemma mixed_positive_integral_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [SFinite ν]
    (f : ℝ → ℝ≥0∞) (M : ℝ≥0) (hf : AEMeasurable f volume)
    (hν : ν = volume.withDensity f) (hb : ∀ᵐ x ∂volume, f x ≤ (M : ℝ≥0∞)) :
    (∫⁻ p, (logKernel p).toENNReal ∂(μ.prod ν)) ≤ 2 * (M : ℝ≥0∞) := by
  rw [lintegral_prod _ measurable_positiveKernel.aemeasurable]
  calc
    _ ≤ ∫⁻ _x : ℝ, 2 * (M : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, localSingularity (x - y) ∂ν) ≤ _
      have hg : Measurable (fun y : ℝ => localSingularity (x - y)) :=
        measurable_localSingularity.comp (measurable_const.sub measurable_id)
      rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hf hg.aemeasurable]
      calc
        _ ≤ ∫⁻ y : ℝ, (M : ℝ≥0∞) * localSingularity (x - y) := by
          apply lintegral_mono_ae
          filter_upwards [hb] with y hy
          exact mul_le_mul_right' hy _
        _ = _ := by rw [lintegral_const_mul _ hg, lintegral_localSingularity_sub, mul_comm]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma integrable_mixed_real_log (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : ℝ → ℝ≥0∞) (M : ℝ≥0) (hf : AEMeasurable f volume)
    (hν : ν = volume.withDensity f) (hb : ∀ᵐ x ∂volume, f x ≤ (M : ℝ≥0∞))
    (hμ₂ : Integrable (fun x : ℝ => x ^ 2) μ) (hν₂ : Integrable (fun x : ℝ => x ^ 2) ν) :
    Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) (μ.prod ν) := by
  apply integrable_real_log_of_parts
  · exact (mixed_positive_integral_le μ ν f M hf hν hb).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
  · have hg : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2) (μ.prod ν) :=
      ((hμ₂.comp_fst ν).add (hν₂.comp_snd μ)).div_const 2
    calc
      (∫⁻ p, (-logKernel p).toENNReal ∂(μ.prod ν)) ≤
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂(μ.prod ν) := by
        apply lintegral_mono
        intro p
        dsimp only
        rw [negativeKernel_eq]
        exact ENNReal.ofReal_le_ofReal (log_sub_le_quadratic p.1 p.2)
      _ = ENNReal.ofReal (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂(μ.prod ν)) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (fun p => by positivity))
      _ < ⊤ := ENNReal.ofReal_lt_top

end LogEnergyPilot.Theorem11
