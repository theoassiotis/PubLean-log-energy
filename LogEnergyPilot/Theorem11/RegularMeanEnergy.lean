import LogEnergyPilot.Theorem11.BoundedDensity

/-! Unconditional finite logarithmic energy of all the mean spectral laws. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma meanMeasure_finite_energy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    positiveEnergy ρ < ⊤ ∧ negativeEnergy ρ < ⊤ ∧
      (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal ∂(ρ.prod ρ)) < ⊤ ∧
      ∃ e : ℝ, (positiveEnergy ρ : EReal) - (negativeEnergy ρ : EReal) = (e : EReal) := by
  obtain ⟨f, M, hf, hdensity, hbound⟩ := meanMeasure_bounded_density P W hW hIndep hlaw n ρ hρ
  exact meanMeasure_finite_energy_of_density P W hW hlaw n ρ hρ f M hf hdensity hbound

lemma exists_mean_energy_values {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) :
    ∃ (ρ : ℕ+ → Measure ℝ) (energy : ℕ+ → ℝ),
      (∀ n (B : Set ℝ), MeasurableSet B → ρ n B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) ∧
      (∀ n, positiveEnergy (ρ n) < ⊤ ∧ negativeEnergy (ρ n) < ⊤ ∧
        (positiveEnergy (ρ n) : EReal) - (negativeEnergy (ρ n) : EReal) = (energy n : EReal)) := by
  obtain ⟨ρ, hρ, _⟩ := exists_unique_meanMeasures P W hW
  have hex (n : ℕ+) : ∃ e : ℝ, (positiveEnergy (ρ n) : EReal) -
      (negativeEnergy (ρ n) : EReal) = (e : EReal) :=
    (meanMeasure_finite_energy P W hW hIndep hlaw n (ρ n) (hρ n)).2.2.2
  choose energy henergy using hex
  refine ⟨ρ, energy, hρ, ?_⟩
  intro n
  have h := meanMeasure_finite_energy P W hW hIndep hlaw n (ρ n) (hρ n)
  exact ⟨h.1, h.2.1, henergy n⟩

end LogEnergyPilot.Theorem11
