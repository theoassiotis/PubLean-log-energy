import LogEnergyPilot.Theorem12.GaussianLaw

/-! Centering, unit second moment and all absolute moments of the circular Gaussian. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma memLp_gaussian_id (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (fun z : ℂ => z) p gaussianMeasure := by
  rw [gaussianMeasure_eq_product, Complex.measurableEquivRealProd.symm.memLp_map_measure_iff]
  have hr := memLp_id_gaussianReal' (μ := 0) (v := (1 / 2)) p hp
  have hre : MemLp (fun x : ℝ × ℝ => (x.1 : ℂ)) p
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := (hr.comp_fst _).ofReal
  have him : MemLp (fun x : ℝ × ℝ => (x.2 : ℂ)) p
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := (hr.comp_snd _).ofReal
  convert hre.add (him.mul_const Complex.I) using 1
  funext x
  exact (Complex.re_add_im _).symm

lemma integrable_gaussian_id : Integrable (fun z : ℂ => z) gaussianMeasure :=
  (memLp_gaussian_id 1 (by norm_num)).integrable (by norm_num)

lemma integrable_gaussian_norm_pow (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ k) gaussianMeasure := by
  by_cases hk : k = 0
  · subst k
    simpa only [pow_zero] using (integrable_const (1 : ℝ))
  · exact (memLp_gaussian_id k (by simp)).integrable_norm_pow hk

lemma integral_gaussian_id : (∫ z : ℂ, z ∂gaussianMeasure) = 0 := by
  rw [gaussianMeasure_eq_product, integral_map
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z : ℂ => z) _ from measurable_id.aestronglyMeasurable)]
  have hi := (memLp_id_gaussianReal (μ := 0) (v := (1 / 2)) 1).integrable (by norm_num)
  have hre : Integrable (fun x : ℝ × ℝ => (x.1 : ℂ))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := (hi.comp_fst _).ofReal
  have him : Integrable (fun x : ℝ × ℝ => (x.2 : ℂ) * Complex.I)
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := (hi.comp_snd _).ofReal.mul_const _
  have heq : (fun x : ℝ × ℝ => Complex.measurableEquivRealProd.symm x) =
      fun x : ℝ × ℝ => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
    funext x
    exact (Complex.re_add_im _).symm
  rw [heq]
  change (∫ x : ℝ × ℝ, (x.1 : ℂ) + (x.2 : ℂ) * Complex.I
    ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) = 0
  rw [integral_add hre him, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_fun_fst (fun x : ℝ => x), integral_fun_snd (fun x : ℝ => x)]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_id_gaussianReal,
    Complex.ofReal_zero, zero_mul, add_zero]

lemma integral_gaussian_norm_sq : (∫ z : ℂ, ‖z‖ ^ 2 ∂gaussianMeasure) = 1 := by
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (1 / 2)) :=
    (memLp_id_gaussianReal (μ := 0) (v := (1 / 2)) 2).integrable_sq
  have hv : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (1 / 2)) = (1 / 2 : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := (1 / 2))
    rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) _ from measurable_id.aemeasurable)] at h
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] using h
  rw [gaussianMeasure_eq_product, integral_map
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.measurableEquivRealProd_symm_apply, ← pow_two]
  change (∫ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2
    ∂((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))) = 1
  rw [integral_add (hi.comp_fst _) (hi.comp_snd _), integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2)]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hv]
  norm_num

end LogEnergyPilot.Theorem12
