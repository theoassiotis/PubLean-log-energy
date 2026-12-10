import LogEnergyPilot.Theorem11.Semicircle
import LogEnergyPilot.Theorem11.CircleLog
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Change of variables between the semicircle density and a weighted circle average. -/

open MeasureTheory Complex Real Metric Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma integral_semicircle_cos (g : ℝ → ℝ) :
    (∫ y, g y ∂semicircleMeasure) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * Real.sin θ ^ 2 := by
  have hanti : AntitoneOn (fun θ : ℝ => 2 * Real.cos θ) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.antitoneOn_cos hx hy hxy) (by norm_num)
  have himage : (fun θ : ℝ => 2 * Real.cos θ) '' Icc 0 Real.pi = Icc (-2 : ℝ) 2 := by
    have h := ContinuousOn.image_Icc_of_antitoneOn Real.pi_pos.le
      (show ContinuousOn (fun θ : ℝ => 2 * Real.cos θ) (Icc 0 Real.pi) by fun_prop) hanti
    simpa only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one] using h
  have hj := integral_image_eq_integral_deriv_smul_of_antitone measurableSet_Icc
    (f := fun θ : ℝ => 2 * Real.cos θ) (f' := fun θ => 2 * -Real.sin θ)
    (fun θ _ => ((Real.hasDerivAt_cos θ).const_mul 2).hasDerivWithinAt) hanti
    (fun y => g y * (Real.sqrt (4 - y ^ 2) / (2 * Real.pi)))
  rw [himage, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hj
  rw [integral_semicircle_eq, hj, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hrad : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    have h : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    rw [h, Real.sqrt_sq (mul_nonneg (by norm_num) hs)]
  dsimp only
  rw [hrad, smul_eq_mul]
  ring

lemma integral_semicircle_eq_circleAverage (g : ℝ → ℝ)
    (hg : CircleIntegrable (fun z : ℂ => g (2 * z.re) * z.im ^ 2) 0 1) :
    (∫ y, g y ∂semicircleMeasure) =
      2 * circleAverage (fun z : ℂ => g (2 * z.re) * z.im ^ 2) 0 1 := by
  have heq (θ : ℝ) : g (2 * (circleMap 0 1 θ).re) * (circleMap 0 1 θ).im ^ 2 =
      g (2 * Real.cos θ) * Real.sin θ ^ 2 := by simp [circleMap]
  change IntervalIntegrable (fun θ => g (2 * (circleMap 0 1 θ).re) * (circleMap 0 1 θ).im ^ 2) volume 0 (2 * Real.pi) at hg
  simp_rw [heq] at hg
  have hi₁ : IntervalIntegrable (fun θ : ℝ => g (2 * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
    hg.mono_set (by
      rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
      exact Icc_subset_Icc le_rfl (by linarith only [Real.pi_pos]))
  have hi₂ : IntervalIntegrable (fun θ : ℝ => g (2 * Real.cos θ) * Real.sin θ ^ 2) volume Real.pi (2 * Real.pi) :=
    hg.mono_set (by
      rw [uIcc_of_le (show Real.pi ≤ 2 * Real.pi by linarith only [Real.pi_pos]),
        uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
      exact Icc_subset_Icc Real.pi_pos.le le_rfl)
  have hsym : (∫ θ in Real.pi..(2 * Real.pi), g (2 * Real.cos θ) * Real.sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => g (2 * Real.cos θ) * Real.sin θ ^ 2)
      (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
    simp only [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [Real.cos_sub, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]
    simp only [one_mul, zero_mul, add_zero, zero_sub, neg_sq]
  rw [integral_semicircle_cos, circleAverage]
  simp_rw [heq]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hsym, smul_eq_mul]
  field_simp
  ring

end LogEnergyPilot.Theorem11
