import LogEnergyPilot.Estimates

open MeasureTheory
open scoped ENNReal NNReal
namespace LogEnergyPilot

/-- Real-line Section 2 estimate and finiteness of logarithmic energy. -/
theorem finite_logarithmic_energy :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (M : ℝ≥0),
    AEMeasurable f (volume : Measure ℝ) →
    μ = (volume : Measure ℝ).withDensity f →
    (∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) →
    Integrable (fun x : ℝ => x ^ 2) μ →
    positiveEnergy μ ≤ 2 * (M : ℝ≥0∞) ∧
    negativeEnergy μ ≤ ENNReal.ofReal (∫ x, x ^ 2 ∂μ) ∧
    (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal
      ∂(μ.prod μ)) < ⊤ ∧
    ∃ e : ℝ, (positiveEnergy μ : EReal) -
      (negativeEnergy μ : EReal) = (e : EReal) := by
  exact finite_logarithmic_energy_proof

end LogEnergyPilot
