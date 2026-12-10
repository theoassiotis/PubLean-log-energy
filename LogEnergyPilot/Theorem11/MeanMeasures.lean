import LogEnergyPilot.Theorem11.EigenvalueMeasurable
import LogEnergyPilot.Theorem11.MeanEnergy
import LogEnergyPilot.Theorem11.Escape

/-! Well-definedness of the actual mean spectral laws of the infinite array. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- The mean spectral family exists and is unique for every measurable array.
No spectral measurability, density or moment estimate is assumed. -/
lemma exists_unique_meanMeasures {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) :
    ∃! ρ : ℕ+ → Measure ℝ, ∀ n (B : Set ℝ), MeasurableSet B →
      ρ n B = ∫⁻ ω, empiricalMeasure W n ω B ∂P := by
  have hex (n : ℕ+) : ∃! ρ : Measure ℝ, ∀ B : Set ℝ, MeasurableSet B →
      ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P :=
    exists_unique_meanMeasure P W n (measurable_eigenvalue W hW n)
  let ρ : ℕ+ → Measure ℝ := fun n => (hex n).choose
  have hρ (n : ℕ+) : ∀ B : Set ℝ, MeasurableSet B →
      ρ n B = ∫⁻ ω, empiricalMeasure W n ω B ∂P := (hex n).choose_spec.1
  refine ⟨ρ, hρ, ?_⟩
  intro ν hν
  funext n
  exact (hex n).choose_spec.2 (ν n) (hν n)

/-- The unit second moment of every concrete mean law, from the entry laws alone. -/
lemma meanMeasure_second_moment_of_entry_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure)
    (n : ℕ+) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    (∫ x : ℝ, x ^ 2 ∂ρ) = 1 :=
  meanMeasure_second_moment P W hW hlaw n (measurable_eigenvalue W hW n) ρ hρ

end LogEnergyPilot.Theorem11
