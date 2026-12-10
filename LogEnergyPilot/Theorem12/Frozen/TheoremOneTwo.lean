import LogEnergyPilot.Theorem12.Proof

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace LogEnergyPilot.Theorem12

/-- Theorem 1.2 of arXiv:2607.24170v2, with every source conclusion. -/
theorem theorem_one_two :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω),
    Measurable X → Measurable G → IndepFun X G P →
    Measure.map X P = bernoulliMeasure → Measure.map G P = gaussianMeasure →
    (∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measurable (fun ω => A n ε ω ij.1 ij.2)) →
    (∀ (n : ℕ+) (ε : NoiseScale), iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) =>
      fun ω => A n ε ω ij.1 ij.2) P) →
    (∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)),
      Measure.map (fun ω => A n ε ω ij.1 ij.2) P = Measure.map (regularizedEntry X G ε) P) →
    ∃ (ν : ℕ+ → NoiseScale → Measure ℂ) (energy : ℕ+ → NoiseScale → ℝ),
      (∀ ε, Measurable (regularizedEntry X G ε) ∧
        Integrable (regularizedEntry X G ε) P ∧ (∫ ω, regularizedEntry X G ε ω ∂P) = 0 ∧
        Integrable (fun ω => ‖regularizedEntry X G ε ω‖ ^ 2) P ∧
        (∫ ω, ‖regularizedEntry X G ε ω‖ ^ 2 ∂P) = 1) ∧
      (∀ ε, Measure.map (regularizedEntry X G ε) P =
          (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (entryDensity ε z)) ∧
        (∀ z, 0 < entryDensity ε z) ∧ AnalyticOnNhd ℝ (entryDensity ε) Set.univ ∧
        (∀ k : ℕ, Integrable (fun ω => ‖regularizedEntry X G ε ω‖ ^ k) P) ∧
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
          P {ω | t < ‖regularizedEntry X G ε ω‖} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2)))) ∧
      (∀ (n : ℕ+) (ε : NoiseScale) (B : Set ℂ), MeasurableSet B →
        Measurable (fun ω => empiricalMeasure A n ε ω B) ∧
        ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) ∧
      (∀ (n : ℕ+) (ε : NoiseScale), IsProbabilityMeasure (ν n ε) ∧
        Integrable (fun z : ℂ => ‖z‖ ^ 2) (ν n ε) ∧
        positiveEnergy (ν n ε) < ⊤ ∧ negativeEnergy (ν n ε) < ⊤ ∧
        (positiveEnergy (ν n ε) : EReal) - (negativeEnergy (ν n ε) : EReal) =
          (energy n ε : EReal)) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : NoiseScale, ε.val < ε₀ →
        (∫ z : ℂ, ‖z‖ ^ 2 ∂(ν 2 ε)) + energy 2 ε <
          (∫ z : ℂ, ‖z‖ ^ 2 ∂(ν 3 ε)) + energy 3 ε := by
  exact theorem_one_two_proof

end LogEnergyPilot.Theorem12
