import LogEnergyPilot.Theorem11.CircleLogSeries

/-! Weighted real logarithmic circle averages in the open disk. -/

open MeasureTheory Complex Real Metric Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma circleIntegrable_weighted_complex_log {a : ℂ} (ha : ‖a‖ < 1) :
    CircleIntegrable (fun z : ℂ => (z.im : ℂ) ^ 2 * Complex.log (1 - a * z)) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  apply ContinuousOn.mul (by fun_prop)
  intro z hz
  simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hz
  have hn : ‖a * z‖ < 1 := by rw [norm_mul, hz, mul_one]; exact ha
  have hslit : 1 - a * z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h := Complex.re_le_norm (a * z)
    simp only [Complex.sub_re, Complex.one_re]
    linarith only [hn, h]
  exact ((Complex.hasDerivAt_log hslit).continuousAt.comp (f := fun w : ℂ => 1 - a * w)
    (by fun_prop : ContinuousAt (fun w : ℂ => 1 - a * w) z)).continuousWithinAt

lemma circleAverage_weighted_log_one_sub {a : ℂ} (ha : ‖a‖ < 1) :
    circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖1 - a * z‖) 0 1 = (a ^ 2).re / 8 := by
  have h := congrArg Complex.re (circleAverage_weighted_complex_log ha)
  have hc := Complex.reCLM.circleAverage_comp_comm
    (f := fun z : ℂ => (z.im : ℂ) ^ 2 * Complex.log (1 - a * z))
    (circleIntegrable_weighted_complex_log ha)
  simp only [Complex.reCLM_apply] at hc
  rw [← hc] at h
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re,
    Complex.div_ofNat_re] using h

lemma circleAverage_weighted_log_norm_sub {a : ℂ} (ha : ‖a‖ < 1) :
    circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 = (a ^ 2).re / 8 := by
  calc
    _ = circleAverage (fun z : ℂ => (z⁻¹).im ^ 2 * Real.log ‖1 - a * z⁻¹‖) 0 1 := by
      apply circleAverage_congr_sphere
      intro z hz
      dsimp only
      simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hz
      have hne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
      have hn : ‖z - a‖ = ‖1 - a * z⁻¹‖ := by
        calc
          _ = ‖z * (1 - a * z⁻¹)‖ := by congr 1; field_simp
          _ = _ := by rw [norm_mul, hz, one_mul]
      rw [Complex.inv_eq_conj hz, Complex.conj_im, neg_sq, ← Complex.inv_eq_conj hz, hn]
    _ = circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖1 - a * z‖) 0 1 :=
      circleAverage_zero_one_congr_inv (f := fun z : ℂ => z.im ^ 2 * Real.log ‖1 - a * z‖)
    _ = _ := circleAverage_weighted_log_one_sub ha

end LogEnergyPilot.Theorem11
