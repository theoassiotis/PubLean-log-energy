import LogEnergyPilot.LocalSingularity

/-! Density and second-moment bounds for the two parts of logarithmic energy. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot

lemma measurable_positiveKernel : Measurable (fun p : ℝ × ℝ => (logKernel p).toENNReal) :=
  measurable_localSingularity.comp (measurable_fst.sub measurable_snd)

lemma negativeKernel_eq (p : ℝ × ℝ) :
    (-logKernel p).toENNReal = ENNReal.ofReal (Real.log (p.1 - p.2)) := by
  by_cases hp : p.1 - p.2 = 0
  · simp only [logKernel, neg_neg, hp, abs_zero, ENNReal.ofReal_zero,
      ENNReal.log_zero, EReal.toENNReal_bot, Real.log_zero, ENNReal.ofReal_zero]
  · rw [logKernel, neg_neg, ENNReal.log_ofReal_of_pos (abs_pos.mpr hp),
      EReal.real_coe_toENNReal, Real.log_abs]

lemma measurable_negativeKernel : Measurable (fun p : ℝ × ℝ => (-logKernel p).toENNReal) := by
  simp_rw [negativeKernel_eq]
  exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
    (measurable_fst.sub measurable_snd))

lemma positiveEnergy_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (M : ℝ≥0)
    (hf : AEMeasurable f (volume : Measure ℝ))
    (hμ : μ = (volume : Measure ℝ).withDensity f)
    (hbound : ∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) :
    positiveEnergy μ ≤ 2 * (M : ℝ≥0∞) := by
  unfold positiveEnergy
  rw [lintegral_prod _ measurable_positiveKernel.aemeasurable]
  calc
    _ ≤ ∫⁻ _x : ℝ, 2 * (M : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, localSingularity (x - y) ∂μ) ≤ _
      have hg : Measurable (fun y : ℝ => localSingularity (x - y)) :=
        measurable_localSingularity.comp (measurable_const.sub measurable_id)
      rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hf hg.aemeasurable]
      calc
        _ ≤ ∫⁻ y : ℝ, (M : ℝ≥0∞) * localSingularity (x - y) := by
          apply lintegral_mono_ae
          filter_upwards [hbound] with y hy
          exact mul_le_mul_right' hy _
        _ = _ := by
          rw [lintegral_const_mul _ hg, lintegral_localSingularity_sub, mul_comm]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma log_sub_le_quadratic (x y : ℝ) :
    Real.log (x - y) ≤ (x ^ 2 + y ^ 2) / 2 := by
  by_cases h : x - y = 0
  · rw [h, Real.log_zero]
    positivity
  · have hlog := Real.log_le_sub_one_of_pos (abs_pos.mpr h)
    rw [Real.log_abs] at hlog
    have hquarter : Real.log (x - y) ≤ (x - y) ^ 2 / 4 := by
      nlinarith [sq_nonneg (|x - y| - 2), sq_abs (x - y)]
    have hquad : (x - y) ^ 2 / 4 ≤ (x ^ 2 + y ^ 2) / 2 := by
      nlinarith [sq_nonneg (x + y)]
    exact hquarter.trans hquad

lemma negativeEnergy_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm2 : Integrable (fun x : ℝ => x ^ 2) μ) :
    negativeEnergy μ ≤ ENNReal.ofReal (∫ x, x ^ 2 ∂μ) := by
  have hg : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2) (μ.prod μ) :=
    ((hm2.comp_fst μ).add (hm2.comp_snd μ)).div_const 2
  have hinner (x : ℝ) : (∫ y, (x ^ 2 + y ^ 2) / 2 ∂μ) =
      (x ^ 2 + ∫ y, y ^ 2 ∂μ) / 2 := by
    rw [integral_div, integral_add (integrable_const _) hm2]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
  have hmoment : (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂(μ.prod μ)) =
      ∫ x, x ^ 2 ∂μ := by
    rw [integral_prod _ hg]
    simp_rw [hinner]
    rw [integral_div, integral_add hm2 (integrable_const _)]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    ring
  calc
    negativeEnergy μ ≤ ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂(μ.prod μ) := by
      apply lintegral_mono
      intro p
      change (-logKernel p).toENNReal ≤ ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) / 2)
      rw [negativeKernel_eq]
      exact ENNReal.ofReal_le_ofReal (log_sub_le_quadratic p.1 p.2)
    _ = ENNReal.ofReal (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂(μ.prod μ)) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hg
      exact Filter.Eventually.of_forall (fun p => by positivity)
    _ = _ := congrArg ENNReal.ofReal hmoment


/-- Implementation of the complete Section 2 real-line estimate. -/
theorem finite_logarithmic_energy_proof :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (M : ℝ≥0),
    AEMeasurable f (volume : Measure ℝ) →
    μ = (volume : Measure ℝ).withDensity f →
    (∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) →
    Integrable (fun x : ℝ => x ^ 2) μ →
    positiveEnergy μ ≤ 2 * (M : ℝ≥0∞) ∧
    negativeEnergy μ ≤ ENNReal.ofReal (∫ x, x ^ 2 ∂μ) ∧
    (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal
      ∂(μ.prod μ)) < ⊤ ∧
    ∃ e : ℝ, (positiveEnergy μ : EReal) -
      (negativeEnergy μ : EReal) = (e : EReal) := by
  intro μ _ f M hf hμ hbound hm2
  have hp := positiveEnergy_le μ f M hf hμ hbound
  have hn := negativeEnergy_le μ hm2
  have hpfin : positiveEnergy μ < ⊤ :=
    hp.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
  have hnfin : negativeEnergy μ < ⊤ := hn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hp, hn, ?_, ?_⟩
  · rw [lintegral_add_left' measurable_positiveKernel.aemeasurable]
    exact ENNReal.add_lt_top.mpr ⟨hpfin, hnfin⟩
  · refine ⟨(positiveEnergy μ).toReal - (negativeEnergy μ).toReal, ?_⟩
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal hpfin.ne,
      EReal.coe_ennreal_toReal hnfin.ne]

end LogEnergyPilot
