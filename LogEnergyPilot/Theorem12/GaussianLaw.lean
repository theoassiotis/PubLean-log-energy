import LogEnergyPilot.Theorem12.MeasureTransforms
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The circular complex Gaussian is the product of two variance-one-half real Gaussians. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma gaussianDensity_coordinates (z : ℂ) :
    gaussianDensity z = gaussianPDFReal 0 (1 / 2) z.re * gaussianPDFReal 0 (1 / 2) z.im := by
  have hπ : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  simp only [gaussianDensity, gaussianPDFReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    sub_zero]
  norm_num only
  rw [show (2 * Real.pi * (1 / 2)) = Real.pi by ring]
  simp only [div_one]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, ← sq, hπ,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [show -(z.re * z.re + z.im * z.im) = -z.re ^ 2 + -z.im ^ 2 by ring]
  exact div_eq_inv_mul _ _

lemma gaussianMeasure_eq_product :
    gaussianMeasure = Measure.map Complex.measurableEquivRealProd.symm
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    map_density_equiv _ _ _ (show Measurable (fun z : ℝ × ℝ =>
      gaussianPDF 0 (1 / 2) z.1 * gaussianPDF 0 (1 / 2) z.2) from
      ((measurable_gaussianPDF _ _).comp measurable_fst).mul
        ((measurable_gaussianPDF _ _).comp measurable_snd)),
    ← Measure.volume_eq_prod, Complex.volume_preserving_equiv_real_prod.symm.map_eq]
  unfold gaussianMeasure
  apply withDensity_congr_ae
  filter_upwards [] with z
  rw [gaussianDensity_coordinates, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

instance gaussian_isProbabilityMeasure : IsProbabilityMeasure gaussianMeasure := by
  rw [gaussianMeasure_eq_product]
  exact Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

lemma gaussianMeasure_map_coordinates :
    Measure.map Complex.measurableEquivRealProd gaussianMeasure =
      (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) := by
  rw [gaussianMeasure_eq_product, Measure.map_map
    Complex.measurableEquivRealProd.measurable Complex.measurableEquivRealProd.symm.measurable]
  change Measure.map id _ = _
  exact Measure.map_id

end LogEnergyPilot.Theorem12
