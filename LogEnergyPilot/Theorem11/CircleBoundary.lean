import LogEnergyPilot.Theorem11.CircleLog
import Mathlib.Analysis.SpecificLimits.Basic

/-! The singular boundary limit for the weighted logarithmic circle average. -/

open MeasureTheory Complex Real Metric Set Filter
open scoped Topology
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma norm_sub_radial_sq {z a : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖z - r • a‖ ^ 2 = r * ‖z - a‖ ^ 2 + (1 - r) ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, hz, ha, real_inner_smul_right,
    Real.norm_eq_abs, abs_of_nonneg hr]
  ring

lemma log_norm_radial_bound {z a : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (hne : z ≠ a)
    {r : ℝ} (hr : (1 / 2 : ℝ) ≤ r) (hr' : r ≤ 1) :
    |Real.log ‖z - r • a‖| ≤ |Real.log ‖z - a‖| + 2 * Real.log 2 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hid := norm_sub_radial_sq hz ha hr0
  have hlow : ‖z - a‖ / 2 ≤ ‖z - r • a‖ := by
    have hm := mul_nonneg (show 0 ≤ r - 1 / 4 by linarith only [hr]) (sq_nonneg ‖z - a‖)
    nlinarith only [hid, hm, sq_nonneg (1 - r), norm_nonneg (z - r • a), norm_nonneg (z - a)]
  have hupp : ‖z - r • a‖ ≤ 2 := by
    have h := norm_sub_le z (r • a)
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, ha, mul_one] at h
    linarith only [h, hr']
  have hd : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp : 0 < ‖z - r • a‖ := (half_pos hd).trans_le hlow
  have hl := Real.log_le_log (half_pos hd) hlow
  have hu := Real.log_le_log hp hupp
  rw [Real.log_div hd.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hl
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply abs_le.mpr
  constructor
  · linarith only [hl, neg_le_abs (Real.log ‖z - a‖), htwo]
  · linarith only [hu, abs_nonneg (Real.log ‖z - a‖), htwo]

lemma circleAverage_weighted_log_norm_sub_boundary {a : ℂ} (ha : ‖a‖ = 1) :
    circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 = (a ^ 2).re / 8 := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr (n : ℕ) : (1 / 2 : ℝ) ≤ r n ∧ r n < 1 := by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    have hp : 0 < (n : ℝ) + 2 := by positivity
    have hi : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num) hn
    dsimp only [r]
    constructor
    · linarith only [hi]
    · exact sub_lt_self _ (one_div_pos.mpr hp)
  have ht : Tendsto r atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hdiag : ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 θ ≠ a := by
    have hc : (circleMap 0 1 ⁻¹' {a}).Countable :=
      (countable_singleton a).preimage_circleMap 0 (by norm_num : (1 : ℝ) ≠ 0)
    exact hc.ae_notMem _
  have hi : CircleIntegrable (fun z : ℂ => Real.log ‖z - a‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  let F : ℕ → ℝ → ℝ := fun n θ =>
    (circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - r n • a‖
  let bound : ℝ → ℝ := fun θ => |Real.log ‖circleMap 0 1 θ - a‖| + 2 * Real.log 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n)
      (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    dsimp only [F]
    have hm : Measurable (fun θ : ℝ => (circleMap 0 1 θ).im ^ 2 *
        Real.log ‖circleMap 0 1 θ - r n • a‖) :=
      ((Complex.continuous_im.comp (continuous_circleMap 0 1)).measurable.pow_const 2).mul
        (Real.measurable_log.comp (((continuous_circleMap 0 1).sub continuous_const).norm.measurable))
    exact hm.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) → ‖F n θ‖ ≤ bound θ := by
    filter_upwards [hdiag] with θ hθ _
    have hz : ‖circleMap 0 1 θ‖ = 1 := by simp only [norm_circleMap_zero, abs_one]
    have hw : |(circleMap 0 1 θ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hz
    have hw₂ : (circleMap 0 1 θ).im ^ 2 ≤ 1 := by
      nlinarith only [hw, abs_nonneg ((circleMap 0 1 θ).im), sq_abs ((circleMap 0 1 θ).im)]
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw₂).trans
      (log_norm_radial_bound hz ha hθ (hr n).1 (hr n).2.le)
  have hib : IntervalIntegrable bound volume 0 (2 * Real.pi) :=
    IntervalIntegrable.add
      (f := fun θ : ℝ => |Real.log ‖circleMap 0 1 θ - a‖|)
      (g := fun _ : ℝ => 2 * Real.log 2) hi.abs intervalIntegrable_const
  have hconv : ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) →
      Tendsto (fun n => F n θ) atTop
        (𝓝 ((circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - a‖)) := by
    filter_upwards [hdiag] with θ hθ _
    have hp : ‖circleMap 0 1 θ - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hθ)
    have harg : Tendsto (fun n => r n • a) atTop (𝓝 a) := by
      simpa only [one_smul] using ht.smul (tendsto_const_nhds (x := a))
    have hnorm : Tendsto (fun n => ‖circleMap 0 1 θ - r n • a‖) atTop
        (𝓝 ‖circleMap 0 1 θ - a‖) :=
      ((tendsto_const_nhds (x := circleMap 0 1 θ)).sub harg).norm
    exact (tendsto_const_nhds (x := (circleMap 0 1 θ).im ^ 2)).mul
      ((Real.continuousAt_log hp).tendsto.comp hnorm)
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (a := 0) (b := 2 * Real.pi) (l := atTop)
    (F := F)
    (f := fun θ => (circleMap 0 1 θ).im ^ 2 * Real.log ‖circleMap 0 1 θ - a‖) bound (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall hbound) hib hconv
  have hlim := (tendsto_const_nhds (x := (2 * Real.pi)⁻¹)).smul hdct
  change Tendsto (fun n => circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - r n • a‖) 0 1)
    atTop (𝓝 (circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1)) at hlim
  have hval (n : ℕ) : circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - r n • a‖) 0 1 =
      ((r n • a) ^ 2).re / 8 := by
    apply circleAverage_weighted_log_norm_sub
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (hr n).1), ha, mul_one]
    exact (hr n).2
  simp_rw [hval] at hlim
  have hlim' : Tendsto (fun n => ((r n • a) ^ 2).re / 8) atTop (𝓝 ((a ^ 2).re / 8)) := by
    have hcomplex := (ht.smul (tendsto_const_nhds (x := a))).pow 2
    have hreal := Complex.continuous_re.tendsto ((1 • a) ^ 2) |>.comp hcomplex
    simpa only [one_smul] using hreal.div_const 8
  exact tendsto_nhds_unique hlim hlim'

lemma circleAverage_weighted_log_norm_sub_closed {a : ℂ} (ha : ‖a‖ ≤ 1) :
    circleAverage (fun z : ℂ => z.im ^ 2 * Real.log ‖z - a‖) 0 1 = (a ^ 2).re / 8 := by
  rcases ha.eq_or_lt with h | h
  · exact circleAverage_weighted_log_norm_sub_boundary h
  · exact circleAverage_weighted_log_norm_sub h

end LogEnergyPilot.Theorem11
