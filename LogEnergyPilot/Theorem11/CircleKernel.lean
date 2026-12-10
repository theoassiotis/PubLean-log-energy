import LogEnergyPilot.Theorem11.SemicircleCircle

/-! Factoring the real logarithmic kernel on the unit circle. -/

open MeasureTheory Complex Real Metric Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma circleIntegrable_weighted_log_norm_sub (a : ℂ) :
    CircleIntegrable (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 := by
  exact (circleIntegrable_log_norm_sub_const (a := a) (c := 0) 1).continuousOn_mul (by fun_prop)

lemma log_distance_circle_factor {x : ℝ} {a b z : ℂ}
    (hs : a + b = (x : ℂ)) (hp : a * b = 1) (hz : ‖z‖ = 1) (hza : z ≠ a) (hzb : z ≠ b) :
    Real.log (x - 2 * z.re) = Real.log ‖z - a‖ + Real.log ‖z - b‖ := by
  have hzprod : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hconj : z + (starRingEnd ℂ) z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hfactor : (z - a) * (z - b) = z * (((2 * z.re - x : ℝ) : ℂ)) := by
    calc
      _ = z ^ 2 - (a + b) * z + a * b := by ring
      _ = z ^ 2 - (x : ℂ) * z + 1 := by rw [hs, hp]
      _ = _ := by rw [Complex.ofReal_sub, ← hconj, ← hzprod]; ring
  have hn : ‖z - a‖ * ‖z - b‖ = |x - 2 * z.re| := by
    rw [← norm_mul, hfactor, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [← Real.log_abs, ← hn, Real.log_mul
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzb))]

lemma integral_semicircle_log_of_roots {x : ℝ} {a b : ℂ}
    (hs : a + b = (x : ℂ)) (hp : a * b = 1) :
    (∫ y : ℝ, -Real.log (x - y) ∂semicircleMeasure) =
      -2 * (circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 +
        circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - b‖) 0 1) := by
  have hdiag (c : ℂ) : ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 θ ≠ c :=
    ((countable_singleton c).preimage_circleMap 0 (by norm_num : (1 : ℝ) ≠ 0)).ae_notMem _
  have hae : ∀ᵐ θ : ℝ ∂volume,
      -Real.log (x - 2 * (circleMap 0 1 θ).re) * (circleMap 0 1 θ).im ^ 2 =
        -((circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - a‖ +
          (circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - b‖) := by
    filter_upwards [hdiag a, hdiag b] with θ ha hb
    rw [log_distance_circle_factor hs hp (by simp only [norm_circleMap_zero, abs_one]) ha hb]
    ring
  have hisum : CircleIntegrable (fun z : ℂ =>
      z.im ^ 2 * Real.log ‖z - a‖ + z.im ^ 2 * Real.log ‖z - b‖) 0 1 :=
    CircleIntegrable.add
      (f := fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖)
      (g := fun z : ℂ => z.im ^ 2 * Real.log ‖z - b‖)
      (circleIntegrable_weighted_log_norm_sub a) (circleIntegrable_weighted_log_norm_sub b)
  have hneg : CircleIntegrable (fun z : ℂ =>
      -(z.im ^ 2 * Real.log ‖z - a‖ + z.im ^ 2 * Real.log ‖z - b‖)) 0 1 := CircleIntegrable.neg
      (f := fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖ + z.im ^ 2 * Real.log ‖z - b‖) hisum
  have hi : CircleIntegrable (fun z : ℂ => -Real.log (x - 2 * z.re) * z.im ^ 2) 0 1 := by
    apply IntervalIntegrable.congr_ae
      (f := fun θ : ℝ => -((circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - a‖ +
        (circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - b‖)) hneg
    exact ae_restrict_of_ae (hae.mono (fun _ h => h.symm))
  rw [integral_semicircle_eq_circleAverage (fun y : ℝ => -Real.log (x - y)) hi]
  have heq : circleAverage (fun z : ℂ => -Real.log (x - 2 * z.re) * z.im ^ 2) 0 1 =
      -circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖ + z.im ^ 2 * Real.log ‖z - b‖) 0 1 := by
    unfold circleAverage
    rw [← smul_neg, ← intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_congr_ae (hae.mono (fun _ h _ => h))
  rw [heq]
  have hadd := circleAverage_add
    (f₁ := fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖)
    (f₂ := fun z : ℂ => z.im ^ 2 * Real.log ‖z - b‖)
    (circleIntegrable_weighted_log_norm_sub a) (circleIntegrable_weighted_log_norm_sub b)
  simp only [Pi.add_def] at hadd
  rw [hadd]
  ring

end LogEnergyPilot.Theorem11
