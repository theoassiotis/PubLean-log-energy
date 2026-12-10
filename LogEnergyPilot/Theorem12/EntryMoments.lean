import LogEnergyPilot.Theorem12.EntryLaw
import LogEnergyPilot.Theorem12.GaussianMoments

/-! All absolute entry moments, centering and unit second moment, from the source laws. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma memLp_regularized_atom (ε : NoiseScale) (x : ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z : ℂ => ((x : ℂ) + (ε.val : ℂ) * z) /
      (Real.sqrt (1 + ε.val ^ 2) : ℂ)) p gaussianMeasure := by
  have hc : MemLp (fun _ : ℂ => (x : ℂ)) p gaussianMeasure := memLp_const _
  have hg : MemLp (fun z : ℂ => (ε.val : ℂ) * z) p gaussianMeasure :=
    (memLp_gaussian_id p hp).const_mul _
  have h : MemLp (fun z : ℂ => (x : ℂ) + (ε.val : ℂ) * z) p gaussianMeasure := hc.add hg
  simpa only [div_eq_mul_inv] using h.mul_const (Real.sqrt (1 + ε.val ^ 2) : ℂ)⁻¹

lemma integrable_regularized_atom_law_pow (ε : NoiseScale) (x : ℝ) (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ k)
      (Measure.map (fun z : ℂ => ((x : ℂ) + (ε.val : ℂ) * z) /
        (Real.sqrt (1 + ε.val ^ 2) : ℂ)) gaussianMeasure) := by
  rw [integrable_map_measure (continuous_norm.pow k).aestronglyMeasurable (by fun_prop)]
  by_cases hk : k = 0
  · subst k
    simpa only [Function.comp_def, pow_zero] using integrable_const (1 : ℝ)
  · exact (memLp_regularized_atom ε x k (by simp)).integrable_norm_pow hk

lemma integrable_regularizedEntry_norm_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) (k : ℕ) : Integrable (fun ω => ‖regularizedEntry X G ε ω‖ ^ k) P := by
  have hi : Integrable (fun z : ℂ => ‖z‖ ^ k) (Measure.map (regularizedEntry X G ε) P) := by
    rw [regularizedEntry_law_mixture P X G hX hG hind hlX hlG ε, integrable_add_measure]
    exact ⟨(integrable_regularized_atom_law_pow ε _ k).smul_measure ENNReal.ofReal_ne_top,
      (integrable_regularized_atom_law_pow ε _ k).smul_measure ENNReal.ofReal_ne_top⟩
  exact hi.comp_measurable (regularizedEntry_measurable X G hX hG ε)

lemma integral_regularized_atom_norm_sq (ε : NoiseScale) (x : ℝ) :
    (∫ z : ℂ, ‖((x : ℂ) + (ε.val : ℂ) * z) /
      (Real.sqrt (1 + ε.val ^ 2) : ℂ)‖ ^ 2 ∂gaussianMeasure) =
      (x ^ 2 + ε.val ^ 2) / (1 + ε.val ^ 2) := by
  have heq : (fun z : ℂ => ‖((x : ℂ) + (ε.val : ℂ) * z) /
      (Real.sqrt (1 + ε.val ^ 2) : ℂ)‖ ^ 2) =
      fun z : ℂ => (x ^ 2 + (2 * x * ε.val) * z.re + ε.val ^ 2 * ‖z‖ ^ 2) /
        (1 + ε.val ^ 2) := by
    funext z
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
    congr 1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, add_zero, sub_zero]
    ring
  have hr : Integrable (fun z : ℂ => z.re) gaussianMeasure := integrable_gaussian_id.re
  have hr0 : (∫ z : ℂ, z.re ∂gaussianMeasure) = 0 := by
    have h := integral_re integrable_gaussian_id
    change (∫ z : ℂ, z.re ∂gaussianMeasure) = (∫ z : ℂ, z ∂gaussianMeasure).re at h
    rw [h, integral_gaussian_id, Complex.zero_re]
  have hlin : Integrable (fun z : ℂ => (2 * x * ε.val) * z.re) gaussianMeasure := hr.const_mul _
  have hleft : Integrable (fun z : ℂ => x ^ 2 + (2 * x * ε.val) * z.re) gaussianMeasure :=
    (integrable_const _).add hlin
  have hright : Integrable (fun z : ℂ => ε.val ^ 2 * ‖z‖ ^ 2) gaussianMeasure :=
    (integrable_gaussian_norm_pow 2).const_mul _
  rw [heq, integral_div, integral_add hleft hright,
    integral_add (integrable_const _) hlin, integral_const,
    integral_const_mul, integral_const_mul, hr0, integral_gaussian_norm_sq]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_zero,
    add_zero, mul_one]

lemma regularizedEntry_centered {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) :
    Integrable (regularizedEntry X G ε) P ∧ (∫ ω, regularizedEntry X G ε ω ∂P) = 0 := by
  obtain ⟨hiX, hmX, _, _⟩ := bernoulli_entry_moments P X hX hlX
  have hiG : Integrable G P := by
    have hi : Integrable (fun z : ℂ => z) (Measure.map G P) := by
      rw [hlG]
      exact integrable_gaussian_id
    exact hi.comp_measurable hG
  have hmG : (∫ ω, G ω ∂P) = 0 := by
    calc
      _ = ∫ z : ℂ, z ∂Measure.map G P :=
        (integral_map hG.aemeasurable (show AEStronglyMeasurable (fun z : ℂ => z) _ from
          measurable_id.aestronglyMeasurable)).symm
      _ = 0 := by rw [hlG, integral_gaussian_id]
  have hiXc : Integrable (fun ω => (X ω : ℂ)) P := hiX.ofReal
  refine ⟨(hiXc.add (hiG.const_mul _)).div_const _, ?_⟩
  unfold regularizedEntry
  rw [integral_div, integral_add hiXc (hiG.const_mul _), integral_const_mul,
    integral_complex_ofReal, hmX, hmG]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_div]

lemma integral_regularizedEntry_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) : (∫ ω, ‖regularizedEntry X G ε ω‖ ^ 2 ∂P) = 1 := by
  have hq := (integrable_regularized_atom_law_pow ε (-1 / Real.sqrt 255) 2).smul_measure
    (c := ENNReal.ofReal commonMass) ENNReal.ofReal_ne_top
  have hp := (integrable_regularized_atom_law_pow ε (Real.sqrt 255) 2).smul_measure
    (c := ENNReal.ofReal rareMass) ENNReal.ofReal_ne_top
  rw [← integral_map (regularizedEntry_measurable X G hX hG ε).aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable,
    regularizedEntry_law_mixture P X G hX hG hind hlX hlG ε,
    integral_add_measure hq hp, integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal commonMass_pos.le, ENNReal.toReal_ofReal rareMass_pos.le,
    smul_eq_mul]
  rw [integral_map (by fun_prop) (continuous_norm.pow 2).aestronglyMeasurable,
    integral_map (by fun_prop) (continuous_norm.pow 2).aestronglyMeasurable,
    integral_regularized_atom_norm_sq, integral_regularized_atom_norm_sq]
  unfold commonMass rareMass
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255)]
  field_simp
  ring

end LogEnergyPilot.Theorem12
