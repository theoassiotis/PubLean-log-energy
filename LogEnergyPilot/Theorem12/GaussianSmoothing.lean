import LogEnergyPilot.Theorem12.EntryLaw

/-! Explicit density of convolution with a nondegenerate circular Gaussian. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Add an independent circular Gaussian of real scale r. -/
def gaussianSmoothing (μ : Measure ℂ) (r : ℝ) : Measure ℂ :=
  Measure.map (fun p : ℂ × ℂ => p.1 + r • p.2) (μ.prod gaussianMeasure)

/-- The literal averaged translated Gaussian density, with no density assumed for μ. -/
def smoothingDensity (μ : Measure ℂ) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((r ^ 2)⁻¹ * gaussianDensity (r⁻¹ • (z - w))) ∂μ

lemma measurable_smoothingKernel (r : ℝ) :
    Measurable (fun p : ℂ × ℂ =>
      ENNReal.ofReal ((r ^ 2)⁻¹ * gaussianDensity (r⁻¹ • (p.1 - p.2)))) := by
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (measurable_gaussianDensity.comp ((measurable_fst.sub measurable_snd).const_smul r⁻¹)))

lemma measurable_smoothingDensity (μ : Measure ℂ) [SFinite μ] (r : ℝ) :
    Measurable (smoothingDensity μ r) := (measurable_smoothingKernel r).lintegral_prod_right'

instance gaussianSmoothing_isProbabilityMeasure (μ : Measure ℂ) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (gaussianSmoothing μ r) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma gaussianSmoothing_withDensity (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (r : ℝ) (hr : r ≠ 0) :
    gaussianSmoothing μ r = (volume : Measure ℂ).withDensity (smoothingDensity μ r) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [gaussianSmoothing, lintegral_map hg (by fun_prop),
    lintegral_prod _ (by fun_prop : AEMeasurable (fun p : ℂ × ℂ => g (p.1 + r • p.2)) _),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_smoothingDensity μ r) hg]
  have hinner (w : ℂ) : (∫⁻ z, g (w + r • z) ∂gaussianMeasure) =
      ∫⁻ z : ℂ, ENNReal.ofReal ((r ^ 2)⁻¹ * gaussianDensity (r⁻¹ • (z - w))) * g z := by
    rw [← lintegral_map hg (show Measurable (fun z : ℂ => w + r • z) from by fun_prop),
      gaussian_affine_law r hr w, lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianDensity; fun_prop) hg]
    rfl
  simp_rw [hinner]
  rw [lintegral_lintegral_swap (by
    exact ((measurable_smoothingKernel r).comp measurable_swap |>.mul
      (hg.comp measurable_snd)).aemeasurable)]
  apply lintegral_congr
  intro z
  change (∫⁻ w, ENNReal.ofReal ((r ^ 2)⁻¹ * gaussianDensity (r⁻¹ • (z - w))) * g z ∂μ) = _
  rw [lintegral_mul_const _ (by unfold gaussianDensity; fun_prop)]
  rfl

lemma smoothingDensity_le (μ : Measure ℂ) [IsProbabilityMeasure μ] (r : ℝ) (z : ℂ) :
    smoothingDensity μ r z ≤ ENNReal.ofReal (1 / (Real.pi * r ^ 2)) := by
  unfold smoothingDensity
  calc
    _ ≤ ∫⁻ _w : ℂ, ENNReal.ofReal (1 / (Real.pi * r ^ 2)) ∂μ := by
      apply lintegral_mono
      intro w
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (r ^ 2)⁻¹ * (1 / Real.pi) :=
          mul_le_mul_of_nonneg_left (gaussianDensity_le _) (inv_nonneg.mpr (sq_nonneg r))
        _ = _ := by ring
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end LogEnergyPilot.Theorem12
