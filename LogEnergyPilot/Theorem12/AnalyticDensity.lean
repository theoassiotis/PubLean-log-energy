import LogEnergyPilot.Theorem12.Scalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Real analyticity of the literal Gaussian and regularized Bernoulli densities. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma analyticAt_complex_norm_sq (z : ℂ) : AnalyticAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z := by
  have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re ^ 2 + w.im ^ 2 := by
    funext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  exact ((Complex.reCLM.analyticAt z).pow 2).add ((Complex.imCLM.analyticAt z).pow 2)

lemma analyticAt_exp_norm_sq_affine (c d : ℂ) (v : ℝ) (z : ℂ) :
    AnalyticAt ℝ (fun w : ℂ => Real.exp (-‖c * w + d‖ ^ 2 / v)) z := by
  have ha : AnalyticAt ℝ (fun w : ℂ => c * w + d) z :=
    (analyticAt_const.fun_mul analyticAt_id).add analyticAt_const
  have hn : AnalyticAt ℝ (fun w : ℂ => ‖c * w + d‖ ^ 2) z :=
    (analyticAt_complex_norm_sq (c * z + d)).comp (f := fun w : ℂ => c * w + d) ha
  have hdiv : AnalyticAt ℝ (fun w : ℂ => -‖c * w + d‖ ^ 2 / v) z := by
    simpa only [div_eq_mul_inv] using hn.neg.fun_mul (analyticAt_const (v := v⁻¹))
  exact hdiv.rexp

lemma analytic_gaussianDensity : AnalyticOnNhd ℝ gaussianDensity Set.univ := by
  intro z _
  have h := (analyticAt_complex_norm_sq z).neg.rexp
  have h' := h.fun_mul (analyticAt_const (v := Real.pi⁻¹))
  simpa only [gaussianDensity, Function.comp_def, div_eq_mul_inv] using h'

lemma analytic_entryDensity (ε : NoiseScale) : AnalyticOnNhd ℝ (entryDensity ε) Set.univ := by
  intro z _
  have hq := analyticAt_exp_norm_sq_affine (Real.sqrt (1 + ε.val ^ 2) : ℂ)
    ((1 / Real.sqrt 255 : ℝ) : ℂ) (ε.val ^ 2) z
  have hp := analyticAt_exp_norm_sq_affine (Real.sqrt (1 + ε.val ^ 2) : ℂ)
    (-(Real.sqrt 255 : ℂ)) (ε.val ^ 2) z
  have hsum := (analyticAt_const (v := commonMass)).fun_mul hq |>.add
    ((analyticAt_const (v := rareMass)).fun_mul hp)
  have h := (analyticAt_const (v := (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2))).fun_mul hsum
  simpa only [entryDensity, sub_eq_add_neg] using h

end LogEnergyPilot.Theorem12
