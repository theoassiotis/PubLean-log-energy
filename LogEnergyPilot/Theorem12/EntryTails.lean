import LogEnergyPilot.Theorem12.EntryMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Exponential square moments and sub-Gaussian norm tails for the regularized entries. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma integrable_complex_gaussian_decay (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖ ^ 2)) (volume : Measure ℂ) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.map_eq, integrable_map_equiv]
  have hi := (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)
  rw [← Measure.volume_eq_prod] at hi
  convert hi using 1
  funext p
  simp only [Function.comp_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.measurableEquivRealProd_symm_apply]
  rw [← Real.exp_add]
  congr 1
  ring

lemma integrable_gaussian_exp_norm_sq (c : ℝ) (hc : c < 1) :
    Integrable (fun z : ℂ => Real.exp (c * ‖z‖ ^ 2)) gaussianMeasure := by
  rw [gaussianMeasure, integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun z : ℂ => ENNReal.ofReal (gaussianDensity z)) from
      ENNReal.measurable_ofReal.comp measurable_gaussianDensity)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hi := (integrable_complex_gaussian_decay (1 - c) (sub_pos.mpr hc)).div_const Real.pi
  convert hi using 1
  funext z
  rw [ENNReal.toReal_ofReal (gaussianDensity_pos z).le, smul_eq_mul, gaussianDensity]
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

lemma regularized_atom_norm_sq_le (ε : NoiseScale) (x : ℝ) (z : ℂ) :
    ‖((x : ℂ) + (ε.val : ℂ) * z) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)‖ ^ 2 ≤
      x ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]
  apply (div_le_iff₀ (show 0 < 1 + ε.val ^ 2 by positivity)).mpr
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, zero_mul, add_zero, sub_zero]
  nlinarith only [sq_nonneg (ε.val * x - z.re), sq_nonneg z.im]

lemma integrable_regularized_atom_exp_sq (ε : NoiseScale) (x : ℝ) :
    Integrable (fun z : ℂ => Real.exp (‖((x : ℂ) + (ε.val : ℂ) * z) /
      (Real.sqrt (1 + ε.val ^ 2) : ℂ)‖ ^ 2 / 2)) gaussianMeasure := by
  have hi := (integrable_gaussian_exp_norm_sq (1 / 2) (by norm_num)).const_mul
    (Real.exp (x ^ 2 / 2))
  apply hi.mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [regularized_atom_norm_sq_le ε x z]

lemma integrable_regularizedEntry_exp_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) :
    Integrable (fun ω => Real.exp (‖regularizedEntry X G ε ω‖ ^ 2 / 2)) P := by
  have hi (x : ℝ) : Integrable (fun z : ℂ => Real.exp (‖z‖ ^ 2 / 2))
      (Measure.map (fun z : ℂ => ((x : ℂ) + (ε.val : ℂ) * z) /
        (Real.sqrt (1 + ε.val ^ 2) : ℂ)) gaussianMeasure) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact integrable_regularized_atom_exp_sq ε x
  have hm : Integrable (fun z : ℂ => Real.exp (‖z‖ ^ 2 / 2))
      (Measure.map (regularizedEntry X G ε) P) := by
    rw [regularizedEntry_law_mixture P X G hX hG hind hlX hlG ε, integrable_add_measure]
    exact ⟨(hi _).smul_measure ENNReal.ofReal_ne_top, (hi _).smul_measure ENNReal.ofReal_ne_top⟩
  exact hm.comp_measurable (regularizedEntry_measurable X G hX hG ε)

lemma regularizedEntry_subGaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | t < ‖regularizedEntry X G ε ω‖} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2)) := by
  let Y := regularizedEntry X G ε
  have hY : Measurable Y := regularizedEntry_measurable X G hX hG ε
  have hi := integrable_regularizedEntry_exp_sq P X G hX hG hind hlX hlG ε
  let C := ∫ ω, Real.exp (‖Y ω‖ ^ 2 / 2) ∂P
  have hC : 0 < C := integral_exp_pos hi
  refine ⟨1 / 2, C, by norm_num, hC, ?_⟩
  intro t ht
  have hmeas : Measurable (fun ω => ENNReal.ofReal (Real.exp (‖Y ω‖ ^ 2 / 2))) := by
    fun_prop
  have hM := meas_ge_le_lintegral_div (μ := P) hmeas.aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (t ^ 2 / 2))).ne'
    (ENNReal.ofReal_ne_top : ENNReal.ofReal (Real.exp (t ^ 2 / 2)) ≠ ⊤)
  calc
    _ ≤ P {ω | ENNReal.ofReal (Real.exp (t ^ 2 / 2)) ≤
        ENNReal.ofReal (Real.exp (‖Y ω‖ ^ 2 / 2))} := by
      apply measure_mono
      intro ω hω
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (sq_le_sq₀ ht (norm_nonneg _) |>.mpr hω.le) (by norm_num)
    _ ≤ _ := hM
    _ = ENNReal.ofReal (C * Real.exp (-(1 / 2) * t ^ 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
      change ENNReal.ofReal (C * Real.exp (-(t ^ 2 / 2))) = _
      rw [show -(t ^ 2 / 2) = -(1 / 2) * t ^ 2 by ring]

end LogEnergyPilot.Theorem12
