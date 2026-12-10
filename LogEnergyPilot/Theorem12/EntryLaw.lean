import LogEnergyPilot.Theorem12.GaussianLaw
import LogEnergyPilot.Theorem12.Bernoulli

/-! Identification of the regularized entry distribution with the literal source density. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma gaussian_affine_law (r : ℝ) (hr : r ≠ 0) (c : ℂ) :
    Measure.map (fun z : ℂ => c + r • z) gaussianMeasure =
      (volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal ((r ^ 2)⁻¹ * gaussianDensity (r⁻¹ • (z - c)))) := by
  rw [show (fun z : ℂ => c + r • z) =
    (fun z : ℂ => c + z) ∘ (fun z : ℂ => r • z) from rfl,
    ← Measure.map_map (show Measurable (fun z : ℂ => c + z) from
      measurable_const.add measurable_id) (measurable_const_smul r),
    gaussianMeasure, map_density_complex_smul r hr _
      (show Measurable (fun z : ℂ => ENNReal.ofReal (gaussianDensity z)) from
        ENNReal.measurable_ofReal.comp measurable_gaussianDensity),
    map_density_complex_add c _ (show Measurable (fun z : ℂ =>
      ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal (gaussianDensity (r⁻¹ • z))) from
      measurable_const.mul ((ENNReal.measurable_ofReal.comp measurable_gaussianDensity).comp
        (measurable_const_smul r⁻¹)))]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg r))).symm

lemma regularized_atom_law (ε : NoiseScale) (x : ℝ) :
    Measure.map (fun z : ℂ => ((x : ℂ) + (ε.val : ℂ) * z) /
      (Real.sqrt (1 + ε.val ^ 2) : ℂ)) gaussianMeasure =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal
        ((1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2) *
          Real.exp (-‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z - (x : ℂ)‖ ^ 2 / ε.val ^ 2))) := by
  have hε : ε.val ≠ 0 := ε.property.ne'
  have hs : Real.sqrt (1 + ε.val ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ε.val ^ 2)).ne'
  have hsc : (Real.sqrt (1 + ε.val ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hεc : (ε.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have heq : (fun z : ℂ => ((x : ℂ) + (ε.val : ℂ) * z) /
      (Real.sqrt (1 + ε.val ^ 2) : ℂ)) =
      fun z : ℂ => ((x : ℂ) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)) +
        (ε.val / Real.sqrt (1 + ε.val ^ 2)) • z := by
    funext z
    rw [Complex.real_smul, Complex.ofReal_div]
    ring
  rw [heq, gaussian_affine_law _ (div_ne_zero hε hs)]
  congr 1
  funext z
  congr 1
  have harg : (ε.val / Real.sqrt (1 + ε.val ^ 2))⁻¹ •
      (z - (x : ℂ) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)) =
      ((Real.sqrt (1 + ε.val ^ 2) : ℂ) * z - (x : ℂ)) / (ε.val : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div]
    field_simp
  rw [gaussianDensity, harg, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ε.property, div_pow]
  have hs2 := Real.sq_sqrt (show 0 ≤ 1 + ε.val ^ 2 by positivity)
  simp only [div_pow, inv_div, hs2, neg_div]
  ring


lemma regularizedEntry_law_mixture {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) :
    Measure.map (regularizedEntry X G ε) P =
      ENNReal.ofReal commonMass • Measure.map (fun z : ℂ =>
        ((-1 / Real.sqrt 255 : ℝ) + (ε.val : ℂ) * z) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)) gaussianMeasure +
      ENNReal.ofReal rareMass • Measure.map (fun z : ℂ =>
        ((Real.sqrt 255 : ℂ) + (ε.val : ℂ) * z) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)) gaussianMeasure := by
  let F : ℝ × ℂ → ℂ := fun p => ((p.1 : ℂ) + (ε.val : ℂ) * p.2) /
    (Real.sqrt (1 + ε.val ^ 2) : ℂ)
  have hF : Measurable F :=
    (Complex.measurable_ofReal.comp measurable_fst |>.add
      (measurable_const.mul measurable_snd)).div_const _
  change Measure.map (F ∘ (fun ω => (X ω, G ω))) P = _
  rw [← Measure.map_map hF (hX.prodMk hG),
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hG.aemeasurable).mp hind, hlX, hlG,
    bernoulliMeasure, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ hF,
    Measure.map_smul, Measure.map_smul,
    Measure.map_map hF measurable_prodMk_left, Measure.map_map hF measurable_prodMk_left]
  rfl

lemma regularizedEntry_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale) :
    Measure.map (regularizedEntry X G ε) P =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (entryDensity ε z)) := by
  rw [regularizedEntry_law_mixture P X G hX hG hind hlX hlG ε,
    regularized_atom_law, regularized_atom_law,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rw [← withDensity_add_left (by fun_prop)]
  congr 1
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul commonMass_pos.le, ← ENNReal.ofReal_mul rareMass_pos.le,
    ← ENNReal.ofReal_add (by dsimp [commonMass]; positivity)
      (by dsimp [rareMass]; positivity)]
  congr 1
  unfold entryDensity
  rw [show (Real.sqrt (1 + ε.val ^ 2) : ℂ) * z - ((-1 / Real.sqrt 255 : ℝ) : ℂ) =
    (Real.sqrt (1 + ε.val ^ 2) : ℂ) * z + ((1 / Real.sqrt 255 : ℝ) : ℂ) by
      push_cast
      ring]
  ring

end LogEnergyPilot.Theorem12
