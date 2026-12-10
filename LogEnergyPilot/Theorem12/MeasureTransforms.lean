import LogEnergyPilot.Theorem12.Scalars
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Density transport under measurable equivalences and real affine complex maps. -/

open MeasureTheory Measure
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma map_density_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (μ.withDensity f) =
      (Measure.map e μ).withDensity (fun y => f (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map_equiv]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (show Measurable (fun x => g (e x)) from hg.comp e.measurable),
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun y => f (e.symm y)) from hf.comp e.symm.measurable) hg,
    lintegral_map_equiv]
  simp only [Pi.mul_apply, e.symm_apply_apply]

lemma map_density_complex_smul (r : ℝ) (hr : r ≠ 0) (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) :
    Measure.map (fun z : ℂ => r • z) ((volume : Measure ℂ).withDensity f) =
      (volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal ((r ^ 2)⁻¹) * f (r⁻¹ • z)) := by
  have h := map_density_equiv (MeasurableEquiv.smul₀ r hr) (volume : Measure ℂ) f hf
  change Measure.map (fun z : ℂ => r • z) ((volume : Measure ℂ).withDensity f) =
    (Measure.map (fun z : ℂ => r • z) volume).withDensity (fun z => f (r⁻¹ • z)) at h
  rw [map_addHaar_smul volume hr, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), withDensity_smul_measure] at h
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

lemma map_density_complex_add (a : ℂ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    Measure.map (fun z : ℂ => a + z) ((volume : Measure ℂ).withDensity f) =
      (volume : Measure ℂ).withDensity (fun z => f (z - a)) := by
  have h := map_density_equiv (MeasurableEquiv.addLeft a) (volume : Measure ℂ) f hf
  change Measure.map (fun z : ℂ => a + z) ((volume : Measure ℂ).withDensity f) =
    (Measure.map (fun z : ℂ => a + z) volume).withDensity (fun z => f (-a + z)) at h
  rw [map_add_left_eq_self (volume : Measure ℂ) a] at h
  simpa only [neg_add_eq_sub] using h

end LogEnergyPilot.Theorem12
