import LogEnergyPilot.Theorem11.Semicircle

/-! Entry moments and support derived from the common semicircle law. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma entry_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) (hlaw : Measure.map X P = semicircleMeasure) :
    Integrable X P ∧ (∫ ω, X ω ∂P) = 0 ∧
      Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) = 1 := by
  have hid : Integrable (fun x : ℝ => x) (Measure.map X P) := by
    rw [hlaw]
    simpa only [pow_one] using integrable_semicircle_pow 1
  have hsq : Integrable (fun x : ℝ => x ^ 2) (Measure.map X P) := by
    rw [hlaw]
    exact integrable_semicircle_pow 2
  refine ⟨hid.comp_measurable hX, ?_, hsq.comp_measurable hX, ?_⟩
  · calc
      _ = ∫ x : ℝ, x ∂Measure.map X P :=
        (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := by rw [hlaw, integral_semicircle_id]
  · calc
      _ = ∫ x : ℝ, x ^ 2 ∂Measure.map X P :=
        (integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))).symm
      _ = 1 := by rw [hlaw, semicircle_second_moment]

lemma entry_ae_mem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) (hlaw : Measure.map X P = semicircleMeasure) :
    ∀ᵐ ω ∂P, X ω ∈ Icc (-2 : ℝ) 2 := by
  rw [ae_iff]
  change P (X ⁻¹' (Icc (-2 : ℝ) 2)ᶜ) = 0
  rw [← Measure.map_apply hX measurableSet_Icc.compl, hlaw, semicircle_compact_support]

end LogEnergyPilot.Theorem11
