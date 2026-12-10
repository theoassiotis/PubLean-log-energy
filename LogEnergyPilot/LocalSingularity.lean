import LogEnergyPilot.Definitions
import Mathlib.MeasureTheory.Group.LIntegral

/-! The real-line local logarithmic singularity, with its infinite value at zero. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot

/-- The kernel retains its positive infinite value on the diagonal. -/
lemma logKernel_diagonal (x : ℝ) : logKernel (x, x) = ⊤ := by
  simp only [logKernel, sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
    EReal.neg_bot]

/-- Positive logarithmic singularity as a function of the displacement. -/
def localSingularity (u : ℝ) : ℝ≥0∞ :=
  (-ENNReal.log (ENNReal.ofReal |u|)).toENNReal

lemma measurable_localSingularity : Measurable localSingularity := by
  have habs : Measurable (fun u : ℝ => |u|) := continuous_abs.measurable
  exact ((ENNReal.measurable_ofReal.comp habs).ennreal_log.neg).ereal_toENNReal

lemma localSingularity_zero : localSingularity 0 = ⊤ := by
  simp only [localSingularity, abs_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
    EReal.neg_bot, EReal.toENNReal_top]

lemma localSingularity_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    localSingularity u = ENNReal.ofReal (-Real.log u) := by
  rw [localSingularity, ENNReal.log_ofReal_of_pos (abs_pos.mpr hu),
    ← EReal.coe_neg, EReal.real_coe_toENNReal, Real.log_abs]

lemma ofReal_neg_log_indicator (u : ℝ) :
    ENNReal.ofReal (-Real.log u) =
      (Ioc (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (-Real.log x)) u := by
  by_cases hu : u ∈ Ioc (-1 : ℝ) 1
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu]
    apply ENNReal.ofReal_eq_zero.mpr
    have habs : 1 ≤ |u| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with hu | hu
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · exact le_trans (by linarith) (le_abs_self u)
    have hlog := Real.log_nonneg habs
    rw [Real.log_abs] at hlog
    exact neg_nonpos.mpr hlog

lemma lintegral_localSingularity :
    (∫⁻ u : ℝ, localSingularity u) = 2 := by
  have hae : ∀ᵐ u : ℝ, u ≠ 0 := by
    simp only [ae_iff, not_not]
    exact measure_singleton 0
  calc
    (∫⁻ u : ℝ, localSingularity u) = ∫⁻ u : ℝ, ENNReal.ofReal (-Real.log u) :=
      lintegral_congr_ae (hae.mono fun _ hu => localSingularity_of_ne_zero hu)
    _ = ∫⁻ u in Ioc (-1 : ℝ) 1, ENNReal.ofReal (-Real.log u) := by
      calc
        _ = ∫⁻ u : ℝ, (Ioc (-1 : ℝ) 1).indicator
            (fun x => ENNReal.ofReal (-Real.log x)) u :=
          lintegral_congr ofReal_neg_log_indicator
        _ = _ := lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ u in Ioc (-1 : ℝ) 1, -Real.log u) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).neg.1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        apply neg_nonneg.mpr
        rw [← Real.log_abs]
        exact Real.log_nonpos (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2⟩)
    _ = 2 := by
      rw [← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
        intervalIntegral.integral_neg, integral_log]
      norm_num

lemma lintegral_localSingularity_sub (x : ℝ) :
    (∫⁻ y : ℝ, localSingularity (x - y)) = 2 := by
  calc
    _ = ∫⁻ y : ℝ, localSingularity (y - x) := by
      apply lintegral_congr
      intro y
      unfold localSingularity
      rw [abs_sub_comm]
    _ = ∫⁻ u : ℝ, localSingularity u := lintegral_sub_right_eq_self localSingularity x
    _ = 2 := lintegral_localSingularity

end LogEnergyPilot
