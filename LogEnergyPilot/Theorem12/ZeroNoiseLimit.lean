import LogEnergyPilot.Theorem12.ZeroNoiseSupport

/-! Weak zero-noise convergence of the actual source mean laws, without an assumed coupling. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BoundedContinuousFunction Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Positive source noise scales approaching zero; no zero scale is added to the carrier. -/
def noiseZeroFilter : Filter NoiseScale := Filter.comap (fun ε : NoiseScale => ε.val) (𝓝 (0 : ℝ))

instance noiseZeroFilter_neBot : NeBot noiseZeroFilter := by
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨δ / 2, by positivity⟩, hball ?_⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ / 2)]
  linarith only [hδ]

lemma noiseZeroFilter_tendsto : Tendsto (fun ε : NoiseScale => ε.val) noiseZeroFilter (𝓝 (0 : ℝ)) :=
  Filter.tendsto_comap

lemma meanMeasure_eq_extended_at_scale {Ω : Type*} [MeasurableSpace Ω]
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
    ν = extendedMeanSpectralMeasure n ε.val := by
  rw [meanMeasure_eq_matrixSpectralLaw P A n ε hA ν hν,
    normalizedMatrix_law_canonical P X G A hX hG hind hlX hlG n ε hA hiA hlA,
    extendedMeanSpectralMeasure, extendedCanonicalMatrix_at_scale]
  rfl

/-- Equation (11)'s weak-limit input, for the actual source laws and every bounded continuous test. -/
theorem meanSpectralMeasure_test_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (n : ℕ+)
    (hA : ∀ (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hiA : ∀ ε : NoiseScale, iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) => fun ω => A n ε ω ij.1 ij.2) P)
    (hlA : ∀ (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : NoiseScale → Measure ℂ)
    (hν : ∀ (ε : NoiseScale) (B : Set ℂ), MeasurableSet B → ν ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P)
    (φ : ℂ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ z, φ z ∂ν ε) noiseZeroFilter (𝓝 (∫ z, φ z ∂zeroNoiseSpectralMeasure n)) := by
  have heq (ε : NoiseScale) := meanMeasure_eq_extended_at_scale P X G A hX hG hind hlX hlG
    n ε (hA ε) (hiA ε) (hlA ε) (ν ε) (hν ε)
  have hc : Tendsto (fun t : ℝ => ∫ z, φ z ∂extendedMeanSpectralMeasure n t) (𝓝 0)
      (𝓝 (∫ z, φ z ∂extendedMeanSpectralMeasure n 0)) :=
    (continuous_integral_extendedMeanSpectralMeasure n φ).continuousAt.tendsto
  have ht := hc.comp noiseZeroFilter_tendsto
  simpa only [Function.comp_apply, heq, extendedMeanSpectralMeasure_zero] using ht

/-- Weak convergence as probability measures, plus the finite support of the concrete limit. -/
theorem meanSpectralMeasure_weak_zero_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (n : ℕ+)
    (hA : ∀ (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hiA : ∀ ε : NoiseScale, iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) => fun ω => A n ε ω ij.1 ij.2) P)
    (hlA : ∀ (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : NoiseScale → Measure ℂ)
    (hν : ∀ (ε : NoiseScale) (B : Set ℂ), MeasurableSet B → ν ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    (∃ q : NoiseScale → ProbabilityMeasure ℂ, (∀ ε, (q ε : Measure ℂ) = ν ε) ∧
      Tendsto q noiseZeroFilter (𝓝 (zeroNoiseSpectralProbability n))) ∧
    ∃ K : Set ℂ, K.Finite ∧ zeroNoiseSpectralMeasure n Kᶜ = 0 := by
  constructor
  · let q : NoiseScale → ProbabilityMeasure ℂ := fun ε =>
      ⟨ν ε, meanMeasure_isProbabilityMeasure P A n ε (ν ε) (hν ε)⟩
    refine ⟨q, fun _ => rfl, ?_⟩
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    exact meanSpectralMeasure_test_tendsto_zero P X G A hX hG hind hlX hlG n hA hiA hlA ν hν φ
  · exact zeroNoiseSpectralMeasure_finite_support n

end LogEnergyPilot.Theorem12
