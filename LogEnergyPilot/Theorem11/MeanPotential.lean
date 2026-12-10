import LogEnergyPilot.Theorem11.EffectivePotential
import LogEnergyPilot.Theorem11.RegularMeanEnergy
import LogEnergyPilot.Theorem11.Escape

/-! The quantitative effective-potential lower bound for the dimension-two mean law. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma meanMeasure_effectivePotential_lower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W 2 ω B ∂P) :
    (p0 ^ 3 / 2) * (3 / 4 - Real.log 2) ≤ ∫ x, effectivePotential x ∂ρ := by
  letI := meanMeasure_isProbabilityMeasure P W 2 ρ hρ
  obtain ⟨K, hK, hnull⟩ := meanMeasure_compact_support P W hW hlaw 2 ρ hρ
  calc
    _ = effectivePotential (3 / Real.sqrt 2) * (p0 ^ 3 / 2) := by
      rw [effectivePotential_threshold, mul_comm]
    _ ≤ effectivePotential (3 / Real.sqrt 2) * ρ.real (Ioi (3 / Real.sqrt 2)) :=
      mul_le_mul_of_nonneg_left (meanMeasure_escape_real_lower P W hW hIndep hlaw ρ hρ)
        (effectivePotential_nonneg _)
    _ ≤ _ := integral_effectivePotential_lower ρ K hK hnull _ eigenvalueThreshold_gt_two.le

end LogEnergyPilot.Theorem11
