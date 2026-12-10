import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Elementary scalar bounds for the Section 3 counterexample. -/

open MeasureTheory Set
open scoped ENNReal

namespace LogEnergyPilot.Theorem11

/-- The deterministic coefficient in the energy gap is strictly positive. -/
lemma energyGapConstant_pos : 0 < (3 / 4 : ℝ) - Real.log 2 := by
  linarith only [Real.log_two_lt_d9]

/-- The Rayleigh-quotient threshold lies strictly outside the semicircle support. -/
lemma eigenvalueThreshold_gt_two : (2 : ℝ) < 3 / Real.sqrt 2 := by
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The explicit Rayleigh quotient on the three-large-entries event. -/
lemma rayleighQuotient_gt_threshold (x y z : ℝ)
    (hx : (3 / 2 : ℝ) < x) (hy : (3 / 2 : ℝ) < y) (hz : (3 / 2 : ℝ) < z) :
    3 / Real.sqrt 2 < (x + z + 2 * y) / (2 * Real.sqrt 2) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ hs (mul_pos (by norm_num) hs)]
  nlinarith

/-- A positive probability mass gives a strictly positive quantitative energy gap. -/
lemma energyGap_pos {p : ℝ} (hp : 0 < p) :
    0 < (p ^ 3 / 2) * (3 / 4 - Real.log 2) :=
  mul_pos (div_pos (pow_pos hp 3) (by norm_num)) energyGapConstant_pos

/-- The numerator of the semicircle density is uniformly bounded by two. -/
lemma semicircleNumerator_le_two (x : ℝ) : Real.sqrt (4 - x ^ 2) ≤ 2 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · nlinarith [sq_nonneg x]

/-- The standard semicircle density is bounded by 1/π. -/
lemma semicircleDensityFormula_le (x : ℝ) :
    Real.sqrt (4 - x ^ 2) / (2 * Real.pi) ≤ 1 / Real.pi := by
  apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
  calc
    Real.sqrt (4 - x ^ 2) ≤ 2 := semicircleNumerator_le_two x
    _ = (1 / Real.pi) * (2 * Real.pi) := by field_simp

/-- Positivity of the density throughout the interior of the semicircle support. -/
lemma semicircleDensityFormula_pos {x : ℝ} (hx : -2 < x) (hx' : x < 2) :
    0 < Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by
  apply div_pos _ (mul_pos (by norm_num) Real.pi_pos)
  apply Real.sqrt_pos.mpr
  nlinarith

/-- Outside the chosen half-open support interval the density is zero. -/
lemma semicircleDensityFormula_eq_zero {x : ℝ} (hx : x ∉ Ioc (-2 : ℝ) 2) :
    Real.sqrt (4 - x ^ 2) / (2 * Real.pi) = 0 := by
  have hs : 4 - x ^ 2 ≤ 0 := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx <;> nlinarith
  rw [Real.sqrt_eq_zero_of_nonpos hs, zero_div]

/-- The density formula integrates to one on its support. -/
lemma integral_semicircleDensityFormula :
    (∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) = 1 := by
  have hscale (x : ℝ) : Real.sqrt (4 - x ^ 2) =
      2 * Real.sqrt (1 - (x / 2) ^ 2) := by
    have h : 4 - x ^ 2 = 4 * (1 - (x / 2) ^ 2) := by ring
    rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hint : (∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2)) = 2 * Real.pi := by
    simp_rw [hscale]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u : ℝ => Real.sqrt (1 - u ^ 2))
        (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [integral_sqrt_one_sub_sq]
    ring
  rw [intervalIntegral.integral_div, hint]
  exact div_self (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))

/-- Normalization of the nonnegative density on the whole line. -/
lemma lintegral_semicircleDensityFormula :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))) = 1 := by
  have hsupport (x : ℝ) : ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) =
      (Ioc (-2 : ℝ) 2).indicator
        (fun u => ENNReal.ofReal (Real.sqrt (4 - u ^ 2) / (2 * Real.pi))) x := by
    by_cases hx : x ∈ Ioc (-2 : ℝ) 2
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, semicircleDensityFormula_eq_zero hx, ENNReal.ofReal_zero]
  have hcont : Continuous (fun x : ℝ => Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
    fun_prop
  calc
    _ = ∫⁻ x : ℝ, (Ioc (-2 : ℝ) 2).indicator
        (fun u => ENNReal.ofReal (Real.sqrt (4 - u ^ 2) / (2 * Real.pi))) x :=
      lintegral_congr hsupport
    _ = ∫⁻ x in Ioc (-2 : ℝ) 2,
        ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) :=
      lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ x in Ioc (-2 : ℝ) 2,
        Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact (hcont.intervalIntegrable (-2) 2).1
      · exact Filter.Eventually.of_forall (fun _ => by positivity)
    _ = 1 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
        integral_semicircleDensityFormula, ENNReal.ofReal_one]

/-- The literal standard semicircle formula defines a probability measure. -/
lemma isProbabilityMeasure_semicircleDensityFormula :
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_semicircleDensityFormula]

/-- The interval used in Theorem 1.1 has strictly positive semicircle mass. -/
lemma semicircleIntervalMass_pos :
    0 < (((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)))).real
        (Ioo (3 / 2 : ℝ) 2)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).withDensity
    (fun x => ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)))
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_semicircleDensityFormula
  have hf : Measurable (fun x : ℝ =>
      ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))) := by fun_prop
  have hs : Function.support (fun x : ℝ =>
      ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))) ∩ Ioo (3 / 2 : ℝ) 2 =
      Ioo (3 / 2 : ℝ) 2 := by
    apply inter_eq_right.mpr
    intro x hx
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (semicircleDensityFormula_pos (by linarith only [hx.1]) hx.2))
  have hpos : 0 < μ (Ioo (3 / 2 : ℝ) 2) := by
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hf, hs,
      Real.volume_Ioo]
    norm_num
  change 0 < (μ (Ioo (3 / 2 : ℝ) 2)).toReal
  exact ENNReal.toReal_pos hpos.ne' (measure_lt_top μ _).ne

end LogEnergyPilot.Theorem11
