import comparators.Solution
import LogEnergyPilot.Frozen.FiniteEnergy
import LogEnergyPilot.Theorem11.Frozen.TheoremOneOne
import LogEnergyPilot.Theorem12.Frozen.TheoremOneTwo
import LogEnergyPilot.Theorem12OpenDisks

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
noncomputable section
namespace LogEnergyVerification

/-- The right-hand limit on the strictly positive noise subtype. -/
def noiseZeroFilter : Filter LogEnergyPilot.Theorem12.NoiseScale :=
  Filter.comap (fun ε : LogEnergyPilot.Theorem12.NoiseScale => ε.val) (𝓝 (0 : ℝ))

/-- Probability that two independent samples agree. -/
def collisionProbability (μ : Measure ℂ) : ℝ≥0∞ :=
  (μ.prod μ) {p : ℂ × ℂ | p.1 = p.2}

open LogEnergyPilot in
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
      (negativeEnergy μ : EReal) = (e : EReal) :=
  LogEnergyPilot.finite_logarithmic_energy

open LogEnergyPilot LogEnergyPilot.Theorem11 in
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
      0 < (p0 ^ 3 / 2) * (3 / 4 - Real.log 2) ∧ F 1 = 3 / 4 :=
  LogEnergyPilot.Theorem11.theorem_one_one

open LogEnergyPilot.Theorem12 in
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
          (∫ z : ℂ, ‖z‖ ^ 2 ∂(ν 3 ε)) + energy 3 ε :=
  LogEnergyPilot.Theorem12.theorem_one_two

open LogEnergyPilot.Theorem12 in
theorem finite_atomic_logarithmic_energy_limsup (q : NoiseScale → ProbabilityMeasure ℂ)
    (α : ProbabilityMeasure ℂ) (hlim : Tendsto q noiseZeroFilter (𝓝 α))
    (hfinite : ∃ K : Set ℂ, K.Finite ∧ (α : Measure ℂ) Kᶜ = 0) (C : ℝ≥0)
    (hdensity : ∀ ε : NoiseScale, ε.val < 1 → ∃ f : ℂ → ℝ≥0∞,
      AEMeasurable f (volume : Measure ℂ) ∧ (q ε : Measure ℂ) = (volume : Measure ℂ).withDensity f ∧
      ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (hm2 : ∀ ε : NoiseScale, ε.val < 1 → Integrable (fun z : ℂ => ‖z‖ ^ 2) (q ε : Measure ℂ)) :
    ∃ e : NoiseScale → ℝ,
      (∀ ε : NoiseScale, ε.val < 1 → (positiveEnergy (q ε : Measure ℂ) : EReal) -
        (negativeEnergy (q ε : Measure ℂ) : EReal) = (e ε : EReal)) ∧
      noiseZeroFilter.limsup (fun ε => ((e ε / Real.log (1 / ε.val) : ℝ) : EReal)) ≤
        ((collisionProbability (α : Measure ℂ)).toReal : EReal) :=
  LogEnergyPilot.Theorem12.finite_atomic_logarithmic_energy_limsup q α hlim hfinite C hdensity hm2

open LogEnergyPilot.Theorem12 in
theorem logarithmic_energy_disjoint_openDisks_lower {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ)
    (c : ι → ℂ) (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 2)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) r) (Metric.ball (c j) r))) :
    ((∑ i, (μ (Metric.ball (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r)) -
      ∫ z : ℂ, ‖z‖ ^ 2 ∂μ : ℝ) : EReal) ≤
      (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) :=
  LogEnergyPilot.Theorem12.logarithmic_energy_disjoint_openDisks_lower μ hm2 c r hr hrsmall hdisj

end LogEnergyVerification

#print axioms LogEnergyComparator.finite_logarithmic_energy

#print axioms LogEnergyComparator.theorem_one_one

#print axioms LogEnergyComparator.theorem_one_two

#print axioms LogEnergyComparator.finite_atomic_logarithmic_energy_limsup

#print axioms LogEnergyComparator.logarithmic_energy_disjoint_openDisks_lower
