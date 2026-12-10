import LogEnergyPilot.Theorem12.Model

/-! Scalar normalizations, density bounds and the numerical separation in Section 4. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma rareMass_pos : 0 < rareMass := by norm_num [rareMass]
lemma commonMass_pos : 0 < commonMass := by norm_num [commonMass]
lemma masses_sum : commonMass + rareMass = 1 := by norm_num [commonMass, rareMass]

lemma logKernel_diagonal (z : ℂ) : logKernel (z, z) = ⊤ := by
  simp only [logKernel, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot]

lemma gaussianDensity_pos (z : ℂ) : 0 < gaussianDensity z :=
  div_pos (Real.exp_pos _) Real.pi_pos

lemma measurable_gaussianDensity : Measurable gaussianDensity := by
  unfold gaussianDensity
  fun_prop

lemma gaussianDensity_le (z : ℂ) : gaussianDensity z ≤ 1 / Real.pi := by
  unfold gaussianDensity
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) Real.pi_pos.le

lemma entryDensity_pos (ε : NoiseScale) (z : ℂ) : 0 < entryDensity ε z := by
  have hε : 0 < ε.val := ε.property
  unfold entryDensity commonMass rareMass
  positivity

lemma measurable_entryDensity (ε : NoiseScale) : Measurable (entryDensity ε) := by
  unfold entryDensity
  fun_prop

lemma entryDensity_le (ε : NoiseScale) (z : ℂ) :
    entryDensity ε z ≤ (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2) := by
  have hq := Real.exp_le_one_iff.mpr (show
    -‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z + (1 / Real.sqrt 255 : ℝ)‖ ^ 2 / ε.val ^ 2 ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have hp := Real.exp_le_one_iff.mpr (show
    -‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z - (Real.sqrt 255 : ℂ)‖ ^ 2 / ε.val ^ 2 ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have hsum : commonMass * Real.exp
        (-‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z + (1 / Real.sqrt 255 : ℝ)‖ ^ 2 / ε.val ^ 2) +
      rareMass * Real.exp
        (-‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z - (Real.sqrt 255 : ℂ)‖ ^ 2 / ε.val ^ 2) ≤ 1 := by
    calc
      _ ≤ commonMass * 1 + rareMass * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hq commonMass_pos.le) (mul_le_mul_of_nonneg_left hp rareMass_pos.le)
      _ = _ := by simpa only [mul_one] using masses_sum
  unfold entryDensity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2) by positivity)

lemma regularizedEntry_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (G : Ω → ℂ) (hX : Measurable X) (hG : Measurable G) (ε : NoiseScale) :
    Measurable (regularizedEntry X G ε) := by
  unfold regularizedEntry
  fun_prop

lemma collision_two_upper_constant : 1 - commonMass ^ 4 / 2 ≤ (65 / 128 : ℝ) := by
  norm_num [commonMass]

lemma collision_three_lower_constant : (595 / 1152 : ℝ) ≤ (5 / 9 : ℝ) * commonMass ^ 18 := by
  norm_num [commonMass]

lemma asymptotic_constants_separated : (65 / 128 : ℝ) < 595 / 1152 := by norm_num

end LogEnergyPilot.Theorem12
