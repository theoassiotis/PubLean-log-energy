import LogEnergyPilot.Theorem11.CircleExterior
import LogEnergyPilot.Theorem11.EffectivePotential
import LogEnergyPilot.Theorem11.MixedLogIntegral

/-! The whole-line logarithmic potential of the variance-one semicircle law. -/

open MeasureTheory Complex Real Metric Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- Absolute convergence at every fixed real argument, including points in the support. -/
lemma integrable_semicircle_log (x : ℝ) :
    Integrable (fun y : ℝ => -Real.log (x - y)) semicircleMeasure := by
  let M : ℝ≥0 := ⟨1 / Real.pi, by positivity⟩
  have hb : ∀ᵐ y ∂(volume : Measure ℝ), semicircleDensity y ≤ (M : ℝ≥0∞) := by
    apply Filter.Eventually.of_forall
    intro y
    simpa only [ENNReal.ofReal, Real.toNNReal_of_nonneg
      (show (0 : ℝ) ≤ 1 / Real.pi by positivity)] using semicircleDensity_le y
  have hi := integrable_mixed_real_log (Measure.dirac x) semicircleMeasure semicircleDensity M
    measurable_semicircleDensity.aemeasurable rfl hb (integrable_dirac (by simp))
    (integrable_semicircle_pow 2)
  simpa only [ae_dirac_eq, Filter.eventually_pure] using hi.prod_right_ae

lemma integral_semicircle_log_inside {x : ℝ} (hx : |x| ≤ 2) :
    (∫ y : ℝ, -Real.log (x - y) ∂semicircleMeasure) = 1 / 2 - x ^ 2 / 4 := by
  have hx' : -1 ≤ x / 2 ∧ x / 2 ≤ 1 := by
    have h := abs_le.mp hx
    constructor <;> linarith only [h.1, h.2]
  let a : ℂ := circleMap 0 1 (Real.arccos (x / 2))
  have ha : ‖a‖ = 1 := by simp only [a, norm_circleMap_zero, abs_one]
  have har : a.re = x / 2 := by
    simp only [a, circleMap, zero_add, Complex.ofReal_one, one_mul,
      Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, Real.exp_zero,
      Complex.mul_im, mul_one, add_zero, Real.cos_arccos hx'.1 hx'.2]
  have hs : a + (starRingEnd ℂ) a = (x : ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, har] <;> ring
  have hp : a * (starRingEnd ℂ) a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hsq : (a ^ 2).re = x ^ 2 / 2 - 1 := by
    have hn := Complex.normSq_eq_norm_sq a
    rw [ha, one_pow, Complex.normSq_apply] at hn
    rw [pow_two, Complex.mul_re]
    rw [har] at hn ⊢
    nlinarith only [hn]
  rw [integral_semicircle_log_of_roots hs hp,
    circleAverage_weighted_log_norm_sub_closed ha.le,
    circleAverage_weighted_log_norm_sub_closed (by simpa only [norm_conj] using ha.le)]
  rw [← map_pow, Complex.conj_re, hsq]
  ring

lemma integral_semicircle_log_outside {x : ℝ} (hx : 2 < x) :
    (∫ y : ℝ, -Real.log (x - y) ∂semicircleMeasure) =
      1 / 2 - x ^ 2 / 4 + effectivePotential x / 2 := by
  let s : ℝ := Real.sqrt (x ^ 2 - 4)
  let a : ℝ := (x - s) / 2
  let b : ℝ := (x + s) / 2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith only [hx])
  have ha0 : 0 < a := by dsimp only [a]; nlinarith only [hsq, hs0, hx]
  have ha1 : a < 1 := by dsimp only [a]; nlinarith only [hsq, hs0, hx]
  have hb1 : 1 < b := by dsimp only [b]; linarith only [hs0, hx]
  have hab : a * b = 1 := by dsimp only [a, b]; nlinarith only [hsq]
  have hsum : (a : ℂ) + (b : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    dsimp only [a, b]
    ring
  have hprod : (a : ℂ) * (b : ℂ) = 1 := by rw [← Complex.ofReal_mul, hab, Complex.ofReal_one]
  have hna : ‖(a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    exact ha1.le
  have hnb : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans (by norm_num) hb1)]
  have hbi : b⁻¹ = a := by
    have hb0 : b ≠ 0 := ne_of_gt (lt_trans (by norm_num) hb1)
    apply mul_right_cancel₀ hb0
    rw [inv_mul_cancel₀ hb0, hab]
  have hpot : effectivePotential x = x * s / 2 - 2 * Real.log b := by
    rw [effectivePotential, abs_of_pos (lt_trans (by norm_num) hx), if_neg hx.not_ge,
      integral_sqrt_sub_four hx.le]
    rfl
  rw [integral_semicircle_log_of_roots hsum hprod,
    circleAverage_weighted_log_norm_sub_closed hna,
    circleAverage_weighted_log_norm_sub_exterior (by rw [hnb]; exact hb1), hnb,
    ← Complex.ofReal_inv, hbi]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hpot]
  have halg : 2 * a ^ 2 = x ^ 2 - x * s - 2 := by
    dsimp only [a]
    nlinarith only [hsq]
  linarith only [halg]

lemma integral_semicircle_log_even (x : ℝ) :
    (∫ y : ℝ, -Real.log (-x - y) ∂semicircleMeasure) =
      ∫ y : ℝ, -Real.log (x - y) ∂semicircleMeasure := by
  rw [integral_semicircle_eq, integral_semicircle_eq]
  have h := intervalIntegral.integral_comp_neg
    (f := fun y : ℝ => -Real.log (-x - y) * (Real.sqrt (4 - y ^ 2) / (2 * Real.pi)))
    (a := (-2 : ℝ)) (b := 2)
  simp only [neg_neg] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [neg_sq, show -x - -y = -(x - y) by ring, Real.log_neg_eq_log]

/-- The literal semicircle potential identity used in equation (8) of the paper. -/
lemma semicircle_logarithmic_potential (x : ℝ) :
    (∫ y : ℝ, -Real.log (x - y) ∂semicircleMeasure) =
      (1 / 2 : ℝ) - x ^ 2 / 4 + effectivePotential x / 2 := by
  by_cases hx : |x| ≤ 2
  · rw [integral_semicircle_log_inside hx, effectivePotential, if_pos hx, zero_div, add_zero]
  · have habs : 2 < |x| := lt_of_not_ge hx
    rcases le_or_gt 0 x with hpos | hneg
    · exact integral_semicircle_log_outside (by rwa [abs_of_nonneg hpos] at habs)
    · have h := integral_semicircle_log_outside (x := -x) (by rwa [abs_of_neg hneg] at habs)
      rw [integral_semicircle_log_even, neg_sq, effectivePotential_even] at h
      exact h

end LogEnergyPilot.Theorem11
