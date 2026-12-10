import LogEnergyPilot.Theorem12.EntryTails
import LogEnergyPilot.Theorem12.AnalyticDensity

/-! The two complete entry-law conclusion groups of the Theorem 1.2. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

theorem regularizedEntry_properties {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure) :
    (∀ ε, Measurable (regularizedEntry X G ε) ∧
      Integrable (regularizedEntry X G ε) P ∧ (∫ ω, regularizedEntry X G ε ω ∂P) = 0 ∧
      Integrable (fun ω => ‖regularizedEntry X G ε ω‖ ^ 2) P ∧
      (∫ ω, ‖regularizedEntry X G ε ω‖ ^ 2 ∂P) = 1) ∧
    (∀ ε, Measure.map (regularizedEntry X G ε) P =
        (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (entryDensity ε z)) ∧
      (∀ z, 0 < entryDensity ε z) ∧ AnalyticOnNhd ℝ (entryDensity ε) Set.univ ∧
      (∀ k : ℕ, Integrable (fun ω => ‖regularizedEntry X G ε ω‖ ^ k) P) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
        P {ω | t < ‖regularizedEntry X G ε ω‖} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2)))) := by
  constructor
  · intro ε
    obtain ⟨hi, hm⟩ := regularizedEntry_centered P X G hX hG hlX hlG ε
    exact ⟨regularizedEntry_measurable X G hX hG ε, hi, hm,
      integrable_regularizedEntry_norm_pow P X G hX hG hind hlX hlG ε 2,
      integral_regularizedEntry_norm_sq P X G hX hG hind hlX hlG ε⟩
  · intro ε
    exact ⟨regularizedEntry_law P X G hX hG hind hlX hlG ε,
      entryDensity_pos ε, analytic_entryDensity ε,
      integrable_regularizedEntry_norm_pow P X G hX hG hind hlX hlG ε,
      regularizedEntry_subGaussian_tail P X G hX hG hind hlX hlG ε⟩

end LogEnergyPilot.Theorem12
