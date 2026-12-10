import LogEnergyPilot.Theorem12.SpectralConvolution
import LogEnergyPilot.Theorem12.FiniteEnergy
import LogEnergyPilot.Theorem12.MeanMoments

/-! Finite logarithmic energy for every actual source mean spectral law. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Both energy parts, absolute integrability and a real witness, from the source premises. -/
theorem meanMeasure_finite_logarithmic_energy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hiA : iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) => fun ω => A n ε ω ij.1 ij.2) P)
    (hlA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    positiveEnergy ν < ⊤ ∧ negativeEnergy ν < ⊤ ∧
    (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal ∂(ν.prod ν)) < ⊤ ∧
    ∃ e : ℝ, (positiveEnergy ν : EReal) - (negativeEnergy ν : EReal) = (e : EReal) := by
  letI := meanMeasure_isProbabilityMeasure P A n ε ν hν
  have hm2 := (meanMeasure_moments_of_entry_laws P X G A hX hG hind hlX hlG n ε hA hlA ν hν).1
  obtain ⟨f, hf, hden, hb⟩ := meanMeasure_bounded_density P X G A hX hG hind hlX hlG n ε hA hiA hlA ν hν
  let M : ℝ≥0 := Real.toNNReal ((n : ℝ) ^ 2 * (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2))
  have hbd : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (M : ℝ≥0∞) := Filter.Eventually.of_forall hb
  obtain ⟨hp, hn, habs, he⟩ := finite_logarithmic_energy ν f M hf.aemeasurable hden hbd hm2
  exact ⟨hp.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top),
    hn.trans_lt ENNReal.ofReal_lt_top, habs, he⟩

end LogEnergyPilot.Theorem12
