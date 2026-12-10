import LogEnergyPilot.Theorem11.ScalarBounds

/-! The source effective potential and its exact value at the escape threshold. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- The literal effective potential from Section 3 of the public paper. -/
def effectivePotential (x : ℝ) : ℝ :=
  if |x| ≤ 2 then 0 else ∫ r in (2 : ℝ)..|x|, Real.sqrt (r ^ 2 - 4)

lemma effectivePotential_nonneg (x : ℝ) : 0 ≤ effectivePotential x := by
  unfold effectivePotential
  split_ifs with h
  · exact le_rfl
  · apply intervalIntegral.integral_nonneg (le_of_lt (lt_of_not_ge h))
    intro r _
    exact Real.sqrt_nonneg _

lemma effectivePotential_even (x : ℝ) : effectivePotential (-x) = effectivePotential x := by
  simp only [effectivePotential, abs_neg]

def potentialPrimitive (r : ℝ) : ℝ :=
  (r * Real.sqrt (r ^ 2 - 4)) / 2 -
    2 * Real.log ((r + Real.sqrt (r ^ 2 - 4)) / 2)

lemma hasDerivAt_potentialPrimitive {r : ℝ} (hr : 2 < r) :
    HasDerivAt potentialPrimitive (Real.sqrt (r ^ 2 - 4)) r := by
  have hpos : 0 < r ^ 2 - 4 := by nlinarith
  have hs : 0 < Real.sqrt (r ^ 2 - 4) := Real.sqrt_pos.mpr hpos
  have harg : 0 < (r + Real.sqrt (r ^ 2 - 4)) / 2 := by positivity
  have hsq := ((hasDerivAt_id r).pow 2).sub_const 4
  have hsqrt := hsq.sqrt hpos.ne'
  have hlog := (((hasDerivAt_id r).add hsqrt).div_const 2).log harg.ne'
  have hderiv := (((hasDerivAt_id r).mul hsqrt).div_const 2).sub (hlog.const_mul 2)
  convert hderiv using 1
  dsimp only [id_eq, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  have hsum : r + Real.sqrt (r ^ 2 - 4) ≠ 0 := by linarith only [hr, hs]
  field_simp [hs.ne', hsum]
  nlinarith [Real.sq_sqrt hpos.le]

lemma continuousOn_potentialPrimitive {b : ℝ} (_hb : 2 ≤ b) :
    ContinuousOn potentialPrimitive (Icc 2 b) := by
  unfold potentialPrimitive
  apply ContinuousOn.sub
  · fun_prop
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log
    · fun_prop
    · intro r hr
      have hpos : 0 < (r + Real.sqrt (r ^ 2 - 4)) / 2 := by
        nlinarith [hr.1, Real.sqrt_nonneg (r ^ 2 - 4)]
      exact hpos.ne'

lemma integral_sqrt_sub_four {b : ℝ} (hb : 2 ≤ b) :
    (∫ r in (2 : ℝ)..b, Real.sqrt (r ^ 2 - 4)) = potentialPrimitive b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (continuousOn_potentialPrimitive hb)
    (fun r hr => hasDerivAt_potentialPrimitive hr.1)
    ((show Continuous (fun r : ℝ => Real.sqrt (r ^ 2 - 4)) by fun_prop).intervalIntegrable 2 b)
  simpa only [potentialPrimitive, show (2 : ℝ) ^ 2 - 4 = 0 by norm_num,
    Real.sqrt_zero, mul_zero, zero_div, add_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, sub_zero] using h

lemma effectivePotential_threshold :
    effectivePotential (3 / Real.sqrt 2) = 3 / 4 - Real.log 2 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht : 0 < 3 / Real.sqrt 2 := div_pos (by norm_num) hs
  rw [effectivePotential, abs_of_pos ht, if_neg eigenvalueThreshold_gt_two.not_ge,
    integral_sqrt_sub_four eigenvalueThreshold_gt_two.le]
  have hsquared : (3 / Real.sqrt 2) ^ 2 - 4 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrad : Real.sqrt ((3 / Real.sqrt 2) ^ 2 - 4) = 1 / Real.sqrt 2 := by
    rw [hsquared, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have harg : (3 / Real.sqrt 2 + 1 / Real.sqrt 2) / 2 = Real.sqrt 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod : (3 / Real.sqrt 2 * (1 / Real.sqrt 2)) / 2 = (3 / 4 : ℝ) := by
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [potentialPrimitive, hrad, harg, hprod]
  have hlog : 2 * Real.log (Real.sqrt 2) = Real.log 2 := by
    have h := Real.log_pow (Real.sqrt 2) 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h.symm
  rw [hlog]


lemma effectivePotential_eq_integral_abs (x : ℝ) :
    effectivePotential x = ∫ r in (2 : ℝ)..|x|, Real.sqrt (r ^ 2 - 4) := by
  unfold effectivePotential
  split_ifs with h
  · symm
    apply intervalIntegral.integral_zero_ae
    apply ae_of_all
    intro r hr
    rw [uIoc_of_ge h] at hr
    apply Real.sqrt_eq_zero_of_nonpos
    nlinarith [abs_nonneg x, hr.1, hr.2]
  · rfl

lemma continuous_effectivePotential : Continuous effectivePotential := by
  have hg : Continuous (fun r : ℝ => Real.sqrt (r ^ 2 - 4)) := by fun_prop
  have hp := intervalIntegral.continuous_primitive (μ := (volume : Measure ℝ))
    (fun a b => hg.intervalIntegrable a b) 2
  have heq : effectivePotential = fun x : ℝ => ∫ r in (2 : ℝ)..|x|, Real.sqrt (r ^ 2 - 4) :=
    funext effectivePotential_eq_integral_abs
  rw [heq]
  exact hp.comp continuous_abs

lemma effectivePotential_monotoneOn : MonotoneOn effectivePotential (Ici 2) := by
  intro x hx y hy hxy
  change 2 ≤ x at hx
  change 2 ≤ y at hy
  rw [effectivePotential_eq_integral_abs, effectivePotential_eq_integral_abs,
    abs_of_nonneg (by linarith only [hx] : (0 : ℝ) ≤ x),
    abs_of_nonneg (by linarith only [hx, hxy] : (0 : ℝ) ≤ y)]
  have hg : Continuous (fun r : ℝ => Real.sqrt (r ^ 2 - 4)) := by fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
    (hg.intervalIntegrable 2 x) (hg.intervalIntegrable x y)
  have hn := intervalIntegral.integral_nonneg (μ := (volume : Measure ℝ)) hxy (fun r _ => Real.sqrt_nonneg (r ^ 2 - 4))
  linarith only [hadd, hn]

lemma integrable_effectivePotential_of_compact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : Set ℝ) (hK : IsCompact K) (hnull : μ Kᶜ = 0) : Integrable effectivePotential μ := by
  have hi : IntegrableOn effectivePotential K μ :=
    continuous_effectivePotential.continuousOn.integrableOn_compact hK
  have hae : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact hnull
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi

lemma integral_effectivePotential_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : Set ℝ) (hK : IsCompact K) (hnull : μ Kᶜ = 0) (q : ℝ) (hq : 2 ≤ q) :
    effectivePotential q * μ.real (Ioi q) ≤ ∫ x, effectivePotential x ∂μ := by
  have hind : Integrable ((Ioi q).indicator (fun _ : ℝ => effectivePotential q)) μ :=
    (integrable_const _).indicator measurableSet_Ioi
  calc
    _ = ∫ x, (Ioi q).indicator (fun _ : ℝ => effectivePotential q) x ∂μ := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono hind (integrable_effectivePotential_of_compact μ K hK hnull)
      (fun x => by
        by_cases hx : x ∈ Ioi q
        · rw [indicator_of_mem hx]
          exact effectivePotential_monotoneOn hq (hq.trans hx.le) hx.le
        · rw [indicator_of_notMem hx]
          exact effectivePotential_nonneg x)

end LogEnergyPilot.Theorem11
