import LogEnergyPilot.Theorem11.Model
import LogEnergyPilot.Theorem11.ScalarBounds
import LogEnergyPilot.Frozen.FiniteEnergy

/-! Normalization, support, moments and finite energy of the semicircle law. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

instance semicircle_isProbabilityMeasure : IsProbabilityMeasure semicircleMeasure :=
  isProbabilityMeasure_semicircleDensityFormula

lemma measurable_semicircleDensity : Measurable semicircleDensity := by
  unfold semicircleDensity
  fun_prop

lemma semicircleDensity_le (x : ℝ) :
    semicircleDensity x ≤ ENNReal.ofReal (1 / Real.pi) :=
  ENNReal.ofReal_le_ofReal (semicircleDensityFormula_le x)

lemma p0_pos : 0 < p0 := semicircleIntervalMass_pos

lemma semicircle_gap_pos : 0 < (p0 ^ 3 / 2) * (3 / 4 - Real.log 2) :=
  energyGap_pos p0_pos

lemma semicircleDensity_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) :
    semicircleDensity x = 0 := by
  have hout : x ∉ Ioc (-2 : ℝ) 2 := fun h => hx ⟨h.1.le, h.2⟩
  rw [semicircleDensity, semicircleDensityFormula_eq_zero hout, ENNReal.ofReal_zero]

lemma semicircle_compact_support : semicircleMeasure (Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [semicircleMeasure, withDensity_apply _ measurableSet_Icc.compl]
  apply (lintegral_eq_zero_iff measurable_semicircleDensity).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
  exact semicircleDensity_eq_zero_of_not_mem hx

lemma ae_semicircle_mem : ∀ᵐ x ∂semicircleMeasure, x ∈ Icc (-2 : ℝ) 2 := by
  rw [ae_iff]
  exact semicircle_compact_support

lemma integrable_semicircle_pow (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) semicircleMeasure := by
  apply (integrable_const (2 ^ k : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_semicircle_mem] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k

lemma integral_semicircle_eq (g : ℝ → ℝ) :
    (∫ x, g x ∂semicircleMeasure) =
      ∫ x in (-2 : ℝ)..2, g x * (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
  have hnonneg (x : ℝ) : 0 ≤ Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by positivity
  rw [semicircleMeasure,
    integral_withDensity_eq_integral_toReal_smul measurable_semicircleDensity
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [semicircleDensity, ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]
  calc
    _ = ∫ x : ℝ, (Ioc (-2 : ℝ) 2).indicator
        (fun u => g u * (Real.sqrt (4 - u ^ 2) / (2 * Real.pi))) x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) * g x = _
        by_cases hx : x ∈ Ioc (-2 : ℝ) 2
        · rw [indicator_of_mem hx]
          exact mul_comm _ _
        · rw [indicator_of_notMem hx, semicircleDensityFormula_eq_zero hx, zero_mul]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]

lemma integral_semicircle_id : (∫ x : ℝ, x ∂semicircleMeasure) = 0 := by
  rw [integral_semicircle_eq]
  have heven (x : ℝ) : Real.sqrt (4 - (-x) ^ 2) / (2 * Real.pi) =
      Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by rw [neg_sq]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ => x * (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)))
    (a := (-2 : ℝ)) (b := 2)
  simp only [heven, neg_mul, intervalIntegral.integral_neg, neg_neg] at hneg
  linarith only [hneg]


lemma integral_sq_sqrt_one_sub_sq :
    (∫ x in (-1 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2)) = Real.pi / 8 := by
  calc
    _ = ∫ x in Real.sin (-(Real.pi / 2))..Real.sin (Real.pi / 2),
        x ^ 2 * Real.sqrt (1 - x ^ 2) := by rw [Real.sin_neg, Real.sin_pi_div_two]
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
        (Real.sin x ^ 2 * Real.sqrt (1 - Real.sin x ^ 2)) * Real.cos x :=
      (intervalIntegral.integral_comp_mul_deriv
        (fun x _ => Real.hasDerivAt_sin x) Real.continuousOn_cos (by fun_prop)).symm
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.sin x ^ 2 * Real.cos x ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      apply MeasureTheory.ae_of_all
      intro x hx
      rw [uIoc_of_le (neg_le_self (le_of_lt (half_pos Real.pi_pos))), mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq hx.1.le hx.2]
      ring
    _ = Real.pi / 8 := by
      rw [integral_sin_sq_mul_cos_sq]
      have hplus : (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi := by ring
      have hminus : (4 : ℝ) * (-(Real.pi / 2)) = -(2 * Real.pi) := by ring
      rw [hplus, hminus, Real.sin_neg, Real.sin_two_pi]
      ring

lemma integral_semicircle_second_moment_formula :
    (∫ x in (-2 : ℝ)..2, x ^ 2 * (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))) = 1 := by
  have hscale (x : ℝ) : x ^ 2 * (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) =
      (8 / (2 * Real.pi)) * ((x / 2) ^ 2 * Real.sqrt (1 - (x / 2) ^ 2)) := by
    have h : 4 - x ^ 2 = 4 * (1 - (x / 2) ^ 2) := by ring
    rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u : ℝ => u ^ 2 * Real.sqrt (1 - u ^ 2))
      (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num only [show (-2 : ℝ) / 2 = -1 by norm_num,
    show (2 : ℝ) / 2 = 1 by norm_num, smul_eq_mul]
  rw [integral_sq_sqrt_one_sub_sq]
  field_simp

lemma semicircle_second_moment : (∫ x : ℝ, x ^ 2 ∂semicircleMeasure) = 1 := by
  rw [integral_semicircle_eq, integral_semicircle_second_moment_formula]

lemma semicircle_finite_energy :
    positiveEnergy semicircleMeasure < ⊤ ∧ negativeEnergy semicircleMeasure < ⊤ ∧
      ∃ e : ℝ, (positiveEnergy semicircleMeasure : EReal) -
        (negativeEnergy semicircleMeasure : EReal) = (e : EReal) := by
  let M : ℝ≥0 := ⟨1 / Real.pi, by positivity⟩
  have hbound : ∀ᵐ x ∂(volume : Measure ℝ), semicircleDensity x ≤ (M : ℝ≥0∞) := by
    apply Filter.Eventually.of_forall
    intro x
    simpa only [ENNReal.ofReal, Real.toNNReal_of_nonneg (show (0 : ℝ) ≤ 1 / Real.pi by positivity)]
      using semicircleDensity_le x
  have h := finite_logarithmic_energy semicircleMeasure semicircleDensity M
    measurable_semicircleDensity.aemeasurable rfl hbound (integrable_semicircle_pow 2)
  refine ⟨h.1.trans_lt ?_, h.2.1.trans_lt ENNReal.ofReal_lt_top, h.2.2.2⟩
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top

end LogEnergyPilot.Theorem11
