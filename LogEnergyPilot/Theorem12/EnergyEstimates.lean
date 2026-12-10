import LogEnergyPilot.Theorem12.Scalars

/-! The complex logarithmic kernel: its singular diagonal and negative-energy moment bound. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma measurable_positiveKernel : Measurable (fun p : ℂ × ℂ => (logKernel p).toENNReal) := by
  unfold logKernel
  exact ((ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).norm)).ennreal_log.neg).ereal_toENNReal

lemma negativeKernel_eq (p : ℂ × ℂ) :
    (-logKernel p).toENNReal = ENNReal.ofReal (Real.log ‖p.1 - p.2‖) := by
  by_cases h : p.1 - p.2 = 0
  · simp only [logKernel, neg_neg, h, norm_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.toENNReal_bot, Real.log_zero, ENNReal.ofReal_zero]
  · rw [logKernel, neg_neg, ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr h), EReal.real_coe_toENNReal]

lemma measurable_negativeKernel : Measurable (fun p : ℂ × ℂ => (-logKernel p).toENNReal) := by
  simp_rw [negativeKernel_eq]
  exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ((measurable_fst.sub measurable_snd).norm))

lemma log_norm_sub_le_quadratic (z w : ℂ) :
    Real.log ‖z - w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  by_cases h : z - w = 0
  · rw [h, norm_zero, Real.log_zero]
    positivity
  · have hl := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr h)
    have hquarter : Real.log ‖z - w‖ ≤ ‖z - w‖ ^ 2 / 4 := by
      nlinarith only [hl, sq_nonneg (‖z - w‖ - 2)]
    have hd := (sq_le_sq₀ (norm_nonneg (z - w)) (add_nonneg (norm_nonneg z) (norm_nonneg w))).mpr
      (norm_sub_le z w)
    have hquad : ‖z - w‖ ^ 2 / 4 ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
      nlinarith only [hd, sq_nonneg (‖z‖ - ‖w‖)]
    exact hquarter.trans hquad

lemma negativeEnergy_le (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ) :
    negativeEnergy μ ≤ ENNReal.ofReal (∫ z, ‖z‖ ^ 2 ∂μ) := by
  have hg : Integrable (fun p : ℂ × ℂ => (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) (μ.prod μ) :=
    ((hm2.comp_fst μ).add (hm2.comp_snd μ)).div_const 2
  have hinner (z : ℂ) : (∫ w, (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 ∂μ) =
      (‖z‖ ^ 2 + ∫ w, ‖w‖ ^ 2 ∂μ) / 2 := by
    rw [integral_div, integral_add (integrable_const _) hm2]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
  have hmoment : (∫ p : ℂ × ℂ, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 ∂(μ.prod μ)) =
      ∫ z, ‖z‖ ^ 2 ∂μ := by
    rw [integral_prod _ hg]
    simp_rw [hinner]
    rw [integral_div, integral_add hm2 (integrable_const _)]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    ring
  calc
    negativeEnergy μ ≤ ∫⁻ p : ℂ × ℂ, ENNReal.ofReal ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) ∂(μ.prod μ) := by
      apply lintegral_mono
      intro p
      change (-logKernel p).toENNReal ≤ ENNReal.ofReal ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)
      rw [negativeKernel_eq]
      exact ENNReal.ofReal_le_ofReal (log_norm_sub_le_quadratic p.1 p.2)
    _ = ENNReal.ofReal (∫ p : ℂ × ℂ, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 ∂(μ.prod μ)) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (fun p => by positivity))
    _ = _ := congrArg ENNReal.ofReal hmoment

lemma negativeEnergy_lt_top (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ) : negativeEnergy μ < ⊤ :=
  (negativeEnergy_le μ hm2).trans_lt ENNReal.ofReal_lt_top

end LogEnergyPilot.Theorem12
