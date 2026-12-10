import LogEnergyPilot.Theorem11.GramKernel

/-! A continuous truncation of the logarithmic singularity by supporting tangents. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- Supporting-tangent regularization; its limit at distance zero is infinite. -/
def regularizedLog (ε d : ℝ) : ℝ :=
  -Real.log (max ε d) + 1 - d / max ε d

lemma regularizedLog_eq_of_pos {ε d : ℝ} (hd : 0 < d) (h : ε ≤ d) :
    regularizedLog ε d = -Real.log d := by
  rw [regularizedLog, max_eq_right h, div_self hd.ne']
  ring

lemma regularizedLog_le_log {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    regularizedLog ε d ≤ -Real.log d := by
  by_cases h : ε ≤ d
  · rw [regularizedLog_eq_of_pos hd h]
  · have hde : d < ε := lt_of_not_ge h
    rw [regularizedLog, max_eq_left hde.le]
    have hratio : 0 < d / ε := div_pos hd hε
    have hl := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div hd.ne' hε.ne'] at hl
    linarith only [hl]

lemma continuous_regularizedLog {ε : ℝ} (hε : 0 < ε) : Continuous (regularizedLog ε) := by
  unfold regularizedLog
  apply Continuous.sub
  · apply Continuous.add _ continuous_const
    apply Continuous.neg
    apply Continuous.log (by fun_prop)
    intro d
    exact ne_of_gt (hε.trans_le (le_max_left ε d))
  · apply Continuous.div continuous_id (by fun_prop)
    intro d
    exact ne_of_gt (hε.trans_le (le_max_left ε d))

lemma integral_triangle_quot {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t - d) / t ^ 2) = Real.log b - Real.log a + d / b - d / a := by
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun r : ℝ => Real.log r + d / r) ((t - d) / t ^ 2) t := by
    have htpos : 0 < t := ha.trans ht.1
    convert ((Real.hasDerivAt_log htpos.ne').add ((hasDerivAt_const t d).div
      (hasDerivAt_id t) htpos.ne')) using 1
    dsimp only [id_eq]
    field_simp
    ring
  have hc : ContinuousOn (fun t : ℝ => Real.log t + d / t) (Icc a b) := by
    apply ContinuousOn.add
    · exact continuousOn_id.log (fun t ht => ne_of_gt (ha.trans_le ht.1))
    · exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (ha.trans_le ht.1))
  have hi : IntervalIntegrable (fun t : ℝ => (t - d) / t ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (ne_of_gt (ha.trans_le ht.1)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hderiv hi
  linarith only [h]

lemma regularizedLog_triangle_formula {ε d R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (_hd : 0 ≤ d) (hdR : d ≤ R) :
    regularizedLog ε d = 1 - Real.log R - d / R +
      ∫ t in ε..R, max (t - d) 0 / t ^ 2 := by
  have hR : 0 < R := hε.trans_le hεR
  have hc : ContinuousOn (fun t : ℝ => max (t - d) 0 / t ^ 2) (Icc ε R) := by
    exact ((continuousOn_id.sub continuousOn_const).sup continuousOn_const).div
      (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (ne_of_gt (hε.trans_le ht.1)))
  by_cases h : d ≤ ε
  · have heq : (∫ t in ε..R, max (t - d) 0 / t ^ 2) =
        ∫ t in ε..R, (t - d) / t ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hεR] at ht
      dsimp only
      rw [max_eq_left (sub_nonneg.mpr (h.trans ht.1))]
    rw [heq, integral_triangle_quot hε hεR, regularizedLog, max_eq_left h]
    ring
  · have hεd : ε ≤ d := le_of_lt (lt_of_not_ge h)
    have hi₁ : IntervalIntegrable (fun t : ℝ => max (t - d) 0 / t ^ 2) volume ε d :=
      (hc.mono (Icc_subset_Icc le_rfl hdR)).intervalIntegrable_of_Icc hεd
    have hi₂ : IntervalIntegrable (fun t : ℝ => max (t - d) 0 / t ^ 2) volume d R :=
      (hc.mono (Icc_subset_Icc hεd le_rfl)).intervalIntegrable_of_Icc hdR
    have hzero : (∫ t in ε..d, max (t - d) 0 / t ^ 2) = 0 := by
      apply intervalIntegral.integral_zero_ae
      apply ae_of_all
      intro t ht
      rw [uIoc_of_le hεd] at ht
      rw [max_eq_right (sub_nonpos.mpr ht.2), zero_div]
    have heq : (∫ t in d..R, max (t - d) 0 / t ^ 2) =
        ∫ t in d..R, (t - d) / t ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hdR] at ht
      dsimp only
      rw [max_eq_left (sub_nonneg.mpr ht.1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hzero, zero_add, heq,
      integral_triangle_quot (hε.trans_le hεd) hdR, regularizedLog, max_eq_right hεd,
      div_self (hε.trans_le hεd).ne']
    ring

end LogEnergyPilot.Theorem11
