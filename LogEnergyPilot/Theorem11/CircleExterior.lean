import LogEnergyPilot.Theorem11.CircleKernel
import LogEnergyPilot.Theorem11.CircleBoundary

/-! The weighted circle logarithm outside the closed unit disk. -/

open MeasureTheory Complex Real Metric Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma circleAverage_im_sq : circleAverage (fun z : ℂ => z.im ^ 2) 0 1 = (1 / 2 : ℝ) := by
  have hi : CircleIntegrable (fun z : ℂ => (1 : ℝ) * z.im ^ 2) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    fun_prop
  have h := integral_semicircle_eq_circleAverage (fun _ => (1 : ℝ)) hi
  simp only [integral_const, measureReal_univ_eq_one, one_smul, one_mul] at h
  linarith only [h]

lemma circleIntegrable_weighted_log_one_sub {a : ℂ} (ha : ‖a‖ < 1) :
    CircleIntegrable (fun z : ℂ => z.im ^ 2 * Real.log ‖1 - a * z‖) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  apply ContinuousOn.mul (by fun_prop)
  intro z hz
  simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hz
  have hne : ‖1 - a * z‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    have hn : ‖a * z‖ < 1 := by rw [norm_mul, hz, mul_one]; exact ha
    rw [← h, norm_one] at hn
    exact lt_irrefl _ hn
  exact ((Real.continuousAt_log hne).comp (f := fun w : ℂ => ‖1 - a * w‖)
    (by fun_prop)).continuousWithinAt

lemma circleAverage_weighted_log_norm_sub_exterior {a : ℂ} (ha : 1 < ‖a‖) :
    circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 =
      Real.log ‖a‖ / 2 + (a⁻¹ ^ 2).re / 8 := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by linarith only [ha] : ‖a‖ ≠ 0)
  have hinv : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ha
  have hi₁ : CircleIntegrable (fun z : ℂ => Real.log ‖a‖ * z.im ^ 2) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    fun_prop
  have hi₂ := circleIntegrable_weighted_log_one_sub hinv
  have heq : circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 =
      circleAverage (fun z : ℂ => Real.log ‖a‖ * z.im ^ 2 + z.im ^ 2 * Real.log ‖1 - a⁻¹ * z‖) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hz
    have hne : z ≠ a := by intro h; rw [h] at hz; linarith only [hz, ha]
    have hfactor : z - a = -a * (1 - a⁻¹ * z) := by field_simp; ring
    have hn : ‖1 - a⁻¹ * z‖ ≠ 0 := by
      intro h
      have h' : ‖z - a‖ = 0 := by rw [hfactor, norm_mul, h, mul_zero]
      exact (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) h'
    dsimp only
    rw [hfactor, norm_mul, norm_neg, Real.log_mul (norm_ne_zero_iff.mpr ha0) hn]
    ring
  rw [heq]
  have hadd := circleAverage_add
    (f₁ := fun z : ℂ => Real.log ‖a‖ * z.im ^ 2)
    (f₂ := fun z : ℂ => z.im ^ 2 * Real.log ‖1 - a⁻¹ * z‖) hi₁ hi₂
  simp only [Pi.add_def] at hadd
  rw [hadd]
  have hscalar : circleAverage (fun z : ℂ => Real.log ‖a‖ * z.im ^ 2) 0 1 =
      Real.log ‖a‖ * circleAverage (fun z : ℂ => z.im ^ 2) 0 1 :=
    circleAverage_fun_smul (𝕜 := ℝ) (a := Real.log ‖a‖) (f := fun z : ℂ => z.im ^ 2)
  rw [hscalar, circleAverage_im_sq, circleAverage_weighted_log_one_sub hinv]
  ring

end LogEnergyPilot.Theorem11
