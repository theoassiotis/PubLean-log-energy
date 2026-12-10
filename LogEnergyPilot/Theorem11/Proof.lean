import LogEnergyPilot.Theorem11.MeanPotential
import LogEnergyPilot.Theorem11.EnergyComparison

/-! Final assembly of the complete Theorem 1.1 statement. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- Proof provider for the exact Theorem 1.1 surface. -/
theorem theorem_one_one_proof :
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
  intro Ω _ P _ W hW hIndep hlaw
  obtain ⟨ρ, energy, hρ, henergy⟩ := exists_mean_energy_values P W hW hIndep hlaw
  have hm2 (n : ℕ+) : (∫ x : ℝ, x ^ 2 ∂(ρ n)) = 1 :=
    meanMeasure_second_moment_of_entry_laws P W hW hlaw n (ρ n) (hρ n)
  have hρ₁ : ρ 1 = semicircleMeasure := meanMeasure_one P W hW hlaw (ρ 1) (hρ 1)
  have he₁ : energy 1 = (1 / 4 : ℝ) := by
    have h := (henergy 1).2.2
    rw [hρ₁, semicircle_logarithmic_energy] at h
    exact (EReal.coe_injective h).symm
  have hF₁ : (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂(ρ 1)) + energy 1 = 3 / 4 := by
    rw [hm2 1, he₁]
    norm_num
  letI := meanMeasure_isProbabilityMeasure P W 2 (ρ 2) (hρ 2)
  obtain ⟨K, hK, hnull⟩ := meanMeasure_compact_support P W hW hlaw 2 (ρ 2) (hρ 2)
  obtain ⟨f, M, hf, hdensity, hbound⟩ := meanMeasure_bounded_density P W hW hIndep hlaw 2 (ρ 2) (hρ 2)
  obtain ⟨e₂, _, _, he₂, hcomparison⟩ := equation_eight (ρ 2) K hK hnull f M hf hdensity hbound
  have heq : e₂ = energy 2 := EReal.coe_injective (he₂.symm.trans (henergy 2).2.2)
  rw [heq] at hcomparison
  have hpotential := meanMeasure_effectivePotential_lower P W hW hIndep hlaw (ρ 2) (hρ 2)
  have hgap : (p0 ^ 3 / 2) * (3 / 4 - Real.log 2) ≤
      ((1 / 2 : ℝ) * (∫ x, x ^ 2 ∂(ρ 2)) + energy 2) -
      ((1 / 2 : ℝ) * (∫ x, x ^ 2 ∂(ρ 1)) + energy 1) := by
    rw [hF₁]
    linarith only [hcomparison, hpotential]
  refine ⟨ρ, energy, measurable_eigenvalue W hW, hρ,
    (fun u => entry_moments P (W u) (hW u) (hlaw u)), ?_, hρ₁,
    meanMeasure_escape_pos P W hW hIndep hlaw (ρ 2) (hρ 2), ?_⟩
  · intro n
    exact ⟨meanMeasure_isProbabilityMeasure P W n (ρ n) (hρ n),
      meanMeasure_compact_support P W hW hlaw n (ρ n) (hρ n),
      meanMeasure_bounded_density P W hW hIndep hlaw n (ρ n) (hρ n),
      integrable_meanMeasure_pow P W hW hlaw n (ρ n) (hρ n) 2, hm2 n,
      (henergy n).1, (henergy n).2.1, (henergy n).2.2⟩
  · exact ⟨hgap, semicircle_gap_pos, hF₁⟩

end LogEnergyPilot.Theorem11
