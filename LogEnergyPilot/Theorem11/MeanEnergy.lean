import LogEnergyPilot.Theorem11.MeanMoments

/-! Applying the proved Section 2 theorem to the concrete mean spectral measures. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- The density step suffices for finite mean spectral energy: probability and
moment integrability are supplied by the concrete model, not assumed separately. -/
lemma meanMeasure_finite_energy_of_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+)
    (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P)
    (f : ℝ → ℝ≥0∞) (M : ℝ≥0) (hf : AEMeasurable f (volume : Measure ℝ))
    (hdensity : ρ = (volume : Measure ℝ).withDensity f)
    (hbound : ∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) :
    positiveEnergy ρ < ⊤ ∧ negativeEnergy ρ < ⊤ ∧
      (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal ∂(ρ.prod ρ)) < ⊤ ∧
      ∃ e : ℝ, (positiveEnergy ρ : EReal) - (negativeEnergy ρ : EReal) = (e : EReal) := by
  letI := meanMeasure_isProbabilityMeasure P W n ρ hρ
  have hm2 := integrable_meanMeasure_pow P W hW hlaw n ρ hρ 2
  have h := finite_logarithmic_energy ρ f M hf hdensity hbound hm2
  exact ⟨h.1.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top),
    h.2.1.trans_lt ENNReal.ofReal_lt_top, h.2.2⟩

end LogEnergyPilot.Theorem11
