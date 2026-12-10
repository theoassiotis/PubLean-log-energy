import LogEnergyPilot.Theorem12.SpectralFiniteEnergy
import LogEnergyPilot.Theorem12.SpectralProperties

/-! Every regularity conclusion of the Theorem 1.2, before the strict comparison. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The exact first four conclusion groups of the theorem. -/
theorem theorem_one_two_regularity :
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
          (energy n ε : EReal)) := by
  intro Ω _ P _ X G A hX hG hind hlX hlG hA hiA hlA
  obtain ⟨ν, hν, hprops⟩ := exists_meanSpectralLaws_moments P X G A hX hG hind hlX hlG hA hlA
  have henergy (n : ℕ+) (ε : NoiseScale) : ∃ e : ℝ,
      positiveEnergy (ν n ε) < ⊤ ∧ negativeEnergy (ν n ε) < ⊤ ∧
      (positiveEnergy (ν n ε) : EReal) - (negativeEnergy (ν n ε) : EReal) = (e : EReal) := by
    have hmean (B : Set ℂ) (hB : MeasurableSet B) :
        ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P := (hν n ε B hB).2
    obtain ⟨hp, hn, _, e, he⟩ := meanMeasure_finite_logarithmic_energy P X G A hX hG hind hlX hlG
      n ε (hA n ε) (hiA n ε) (hlA n ε) (ν n ε) hmean
    exact ⟨e, hp, hn, he⟩
  let energy : ℕ+ → NoiseScale → ℝ := fun n ε => (henergy n ε).choose
  obtain ⟨hentries, hdensity⟩ := regularizedEntry_properties P X G hX hG hind hlX hlG
  refine ⟨ν, energy, hentries, hdensity, hν, ?_⟩
  intro n ε
  obtain ⟨hp, hn, he⟩ := (henergy n ε).choose_spec
  exact ⟨(hprops n ε).1, (hprops n ε).2.1, hp, hn, he⟩

end LogEnergyPilot.Theorem12
