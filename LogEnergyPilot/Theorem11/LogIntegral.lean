import LogEnergyPilot.Frozen.FiniteEnergy

/-! Real integral representations valid after proving the diagonal is null.
The extended-real kernel itself retains its infinite diagonal value. -/

open MeasureTheory
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma ae_ne_diagonal_of_positiveEnergy_lt_top (μ : Measure ℝ)
    (hp : positiveEnergy μ < ⊤) : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
  filter_upwards [ae_lt_top measurable_positiveKernel hp.ne] with p hfinite
  intro heq
  have hk : (logKernel p).toENNReal = ⊤ := by
    obtain ⟨x, y⟩ := p
    dsimp at heq
    subst y
    rw [logKernel_diagonal, EReal.toENNReal_top]
  exact hfinite.ne hk

lemma positiveKernel_eq_of_ne_diagonal {p : ℝ × ℝ} (hp : p.1 ≠ p.2) :
    (logKernel p).toENNReal = ENNReal.ofReal (-Real.log (p.1 - p.2)) :=
  localSingularity_of_ne_zero (sub_ne_zero.mpr hp)

lemma integrable_real_logKernel (μ : Measure ℝ) (hp : positiveEnergy μ < ⊤)
    (hn : negativeEnergy μ < ⊤) :
    Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) (μ.prod μ) := by
  have hip := integrable_toReal_of_lintegral_ne_top measurable_positiveKernel.aemeasurable hp.ne
  have hin := integrable_toReal_of_lintegral_ne_top measurable_negativeKernel.aemeasurable hn.ne
  apply (hip.sub hin).congr
  filter_upwards [ae_ne_diagonal_of_positiveEnergy_lt_top μ hp] with p hne
  rw [Pi.sub_apply, positiveKernel_eq_of_ne_diagonal hne, negativeKernel_eq]
  by_cases h : 0 ≤ Real.log (p.1 - p.2)
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), ENNReal.toReal_zero,
      ENNReal.toReal_ofReal h]
    ring
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (by linarith only [le_of_not_ge h] : 0 ≤ -Real.log (p.1 - p.2))]
    ring

lemma logEnergy_eq_integral (μ : Measure ℝ) (hp : positiveEnergy μ < ⊤)
    (hn : negativeEnergy μ < ⊤) :
    (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) =
      ((∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod μ) : ℝ) : EReal) := by
  have hpos : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (-Real.log (p.1 - p.2)) ∂(μ.prod μ)) =
      positiveEnergy μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_ne_diagonal_of_positiveEnergy_lt_top μ hp] with p hne
    exact (positiveKernel_eq_of_ne_diagonal hne).symm
  have hneg : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (- -Real.log (p.1 - p.2)) ∂(μ.prod μ)) =
      negativeEnergy μ := by
    simp only [neg_neg, negativeEnergy, negativeKernel_eq]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_real_logKernel μ hp hn),
    hpos, hneg, EReal.coe_sub, EReal.coe_ennreal_toReal hp.ne, EReal.coe_ennreal_toReal hn.ne]

end LogEnergyPilot.Theorem11
