import LogEnergyPilot.Theorem11.Proof

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace LogEnergyPilot.Theorem11

/-- Theorem 1.1 of arXiv:2607.24170v2, with every source conclusion. -/
theorem theorem_one_one :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : UpperIndex → Ω → ℝ),
    (∀ u, Measurable (W u)) →
    iIndepFun W P →
    (∀ u, Measure.map (W u) P = semicircleMeasure) →
    ∃ (ρ : ℕ+ → Measure ℝ) (energy : ℕ+ → ℝ),
      (∀ n k, Measurable (eigenvalue W n k)) ∧
      (∀ n (B : Set ℝ), MeasurableSet B →
        ρ n B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) ∧
      (∀ u, Integrable (W u) P ∧ (∫ ω, W u ω ∂P) = 0 ∧
        Integrable (fun ω => (W u ω) ^ 2) P ∧ (∫ ω, (W u ω) ^ 2 ∂P) = 1) ∧
      (∀ n, IsProbabilityMeasure (ρ n) ∧
        (∃ K : Set ℝ, IsCompact K ∧ ρ n Kᶜ = 0) ∧
        (∃ (f : ℝ → ℝ≥0∞) (M : ℝ≥0), AEMeasurable f (volume : Measure ℝ) ∧
          ρ n = (volume : Measure ℝ).withDensity f ∧
          (∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞))) ∧
        Integrable (fun x : ℝ => x ^ 2) (ρ n) ∧ (∫ x, x ^ 2 ∂(ρ n)) = 1 ∧
        positiveEnergy (ρ n) < ⊤ ∧ negativeEnergy (ρ n) < ⊤ ∧
        (positiveEnergy (ρ n) : EReal) - (negativeEnergy (ρ n) : EReal) = (energy n : EReal)) ∧
      ρ 1 = semicircleMeasure ∧
      0 < ρ 2 (Ioi 2) ∧
      let F : ℕ+ → ℝ := fun n => (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂(ρ n)) + energy n
      (p0 ^ 3 / 2) * (3 / 4 - Real.log 2) ≤ F 2 - F 1 ∧
      0 < (p0 ^ 3 / 2) * (3 / 4 - Real.log 2) ∧ F 1 = 3 / 4 := by
  exact theorem_one_one_proof

end LogEnergyPilot.Theorem11
