import LogEnergyPilot.Theorem12.MeanMoments
import LogEnergyPilot.Theorem12.EnergyEstimates

/-! Expected spectral laws: measurability, probability, second moments and negative energy. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The expected spectral laws exist with noise-uniform moment bounds.
Every premise is inherited from the source model; no spectral regularity is assumed. -/
theorem exists_meanSpectralLaws_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (hA : ∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)),
      Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hlA : ∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)),
      Measure.map (fun ω => A n ε ω ij.1 ij.2) P = Measure.map (regularizedEntry X G ε) P) :
    ∃ ν : ℕ+ → NoiseScale → Measure ℂ,
      (∀ (n : ℕ+) (ε : NoiseScale) (B : Set ℂ), MeasurableSet B →
        Measurable (fun ω => empiricalMeasure A n ε ω B) ∧
        ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) ∧
      ∀ (n : ℕ+) (ε : NoiseScale), IsProbabilityMeasure (ν n ε) ∧
        Integrable (fun z : ℂ => ‖z‖ ^ 2) (ν n ε) ∧
        negativeEnergy (ν n ε) < ⊤ ∧ (∫ z : ℂ, ‖z‖ ^ 2 ∂(ν n ε)) ≤ (n : ℝ) ^ 3 := by
  obtain ⟨ν, hν, hprob⟩ := exists_meanSpectralLaws P A hA
  refine ⟨ν, hν, ?_⟩
  intro n ε
  have hmean (B : Set ℂ) (hB : MeasurableSet B) :
      ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P := (hν n ε B hB).2
  obtain ⟨hi, hb⟩ := meanMeasure_moments_of_entry_laws P X G A hX hG hind hlX hlG
    n ε (hA n ε) (hlA n ε) (ν n ε) hmean
  letI := hprob n ε
  exact ⟨hprob n ε, hi, negativeEnergy_lt_top (ν n ε) hi, hb⟩

end LogEnergyPilot.Theorem12
