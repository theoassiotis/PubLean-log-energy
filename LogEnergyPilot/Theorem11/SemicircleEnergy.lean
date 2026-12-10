import LogEnergyPilot.Theorem11.SemicirclePotential
import LogEnergyPilot.Theorem11.LogIntegral

/-! Exact logarithmic energy of the variance-one semicircle law. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma integral_semicircle_log_energy :
    (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(semicircleMeasure.prod semicircleMeasure)) =
      (1 / 4 : ℝ) := by
  have hf := semicircle_finite_energy
  have hi := integrable_real_logKernel semicircleMeasure hf.1 hf.2.1
  rw [integral_prod _ hi]
  have heq : (∫ x : ℝ, ∫ y : ℝ, -Real.log (x - y) ∂semicircleMeasure ∂semicircleMeasure) =
      ∫ x : ℝ, (1 / 2 : ℝ) - x ^ 2 / 4 ∂semicircleMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_semicircle_mem] with x hx
    exact integral_semicircle_log_inside (abs_le.mpr hx)
  rw [heq, integral_sub (integrable_const _) ((integrable_semicircle_pow 2).div_const 4),
    integral_const, integral_div, semicircle_second_moment, measureReal_univ_eq_one, one_smul]
  norm_num

/-- Exact energy, using both finite parts of the extended-real kernel. -/
lemma semicircle_logarithmic_energy :
    (positiveEnergy semicircleMeasure : EReal) - (negativeEnergy semicircleMeasure : EReal) =
      ((1 / 4 : ℝ) : EReal) := by
  have hf := semicircle_finite_energy
  rw [logEnergy_eq_integral semicircleMeasure hf.1 hf.2.1, integral_semicircle_log_energy]

end LogEnergyPilot.Theorem11
