import LogEnergyPilot.Theorem12.SpectrumMeasurable

/-! Construction and uniqueness of the expected empirical complex spectral laws. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma exists_unique_meanMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2)) :
    ∃! ν : Measure ℂ, ∀ B : Set ℂ, MeasurableSet B →
      ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P := by
  let ν : Measure ℂ := Measure.ofMeasurable
    (fun B _ => ∫⁻ ω, empiricalMeasure A n ε ω B ∂P)
    (by simp only [measure_empty, lintegral_zero])
    (by
      intro B hB hdisj
      simp_rw [measure_iUnion hdisj hB]
      exact lintegral_tsum (fun i =>
        (measurable_empiricalMeasure_apply A n ε hA (B i) (hB i)).aemeasurable))
  refine ⟨ν, ?_, ?_⟩
  · intro B hB
    exact Measure.ofMeasurable_apply B hB
  · intro ρ hρ
    apply Measure.ext
    intro B hB
    have hmean : ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P :=
      Measure.ofMeasurable_apply B hB
    exact (hρ B hB).trans hmean.symm

lemma meanMeasure_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    IsProbabilityMeasure ν := by
  constructor
  rw [hν univ MeasurableSet.univ]
  have hu (ω : Ω) : empiricalMeasure A n ε ω univ = 1 := by
    letI := empiricalMeasure_isProbabilityMeasure A n ε ω
    exact measure_univ
  simp only [hu, lintegral_const, measure_univ, mul_one]

lemma meanMeasure_eq_average_maps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) :
    ν = (n : ℝ≥0∞)⁻¹ • ∑ k : Fin (n : ℕ),
      Measure.map (fun ω => (matrixSpectrum n (normalizedMatrix A n ε ω)).val k) P := by
  have hEig (k : Fin (n : ℕ)) :
      Measurable (fun ω => (matrixSpectrum n (normalizedMatrix A n ε ω)).val k) :=
    measurable_matrixSpectrum_coordinate n (normalizedMatrix A n ε)
      (measurable_complex_normalizedMatrix A n ε hA) k
  apply Measure.ext
  intro B hB
  rw [hν B hB, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
  simp_rw [empiricalMeasure_apply_spectrum A n ε _ B hB]
  have hsum : Measurable (fun ω => ∑ k : Fin (n : ℕ),
      B.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
        ((matrixSpectrum n (normalizedMatrix A n ε ω)).val k)) :=
    Finset.measurable_sum _ (fun k _ => (measurable_const.indicator hB).comp (hEig k))
  rw [lintegral_const_mul _ hsum,
    lintegral_finset_sum (f := fun (k : Fin (n : ℕ)) (ω : Ω) =>
      B.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
        ((matrixSpectrum n (normalizedMatrix A n ε ω)).val k))
      Finset.univ (fun k _ => (measurable_const.indicator hB).comp (hEig k))]
  simp_rw [lintegral_indicator_const_comp (hEig _) hB, one_mul, Measure.map_apply (hEig _) hB]

lemma exists_unique_meanMeasures {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : MatrixFamily Ω)
    (hA : ∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)),
      Measurable (fun ω => A n ε ω ij.1 ij.2)) :
    ∃! ν : ℕ+ → NoiseScale → Measure ℂ,
      ∀ (n : ℕ+) (ε : NoiseScale) (B : Set ℂ), MeasurableSet B →
        ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P := by
  have hex (n : ℕ+) (ε : NoiseScale) := exists_unique_meanMeasure P A n ε (hA n ε)
  let ν : ℕ+ → NoiseScale → Measure ℂ := fun n ε => (hex n ε).choose
  have hν (n : ℕ+) (ε : NoiseScale) : ∀ B : Set ℂ, MeasurableSet B →
      ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P := (hex n ε).choose_spec.1
  refine ⟨ν, hν, ?_⟩
  intro ρ hρ
  funext n ε
  exact (hex n ε).choose_spec.2 (ρ n ε) (hρ n ε)

/-- The exact Borel-set expectation conclusion, together with probability normalization. -/
theorem exists_meanSpectralLaws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : MatrixFamily Ω)
    (hA : ∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)),
      Measurable (fun ω => A n ε ω ij.1 ij.2)) :
    ∃ ν : ℕ+ → NoiseScale → Measure ℂ,
      (∀ (n : ℕ+) (ε : NoiseScale) (B : Set ℂ), MeasurableSet B →
        Measurable (fun ω => empiricalMeasure A n ε ω B) ∧
        ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P) ∧
      ∀ (n : ℕ+) (ε : NoiseScale), IsProbabilityMeasure (ν n ε) := by
  obtain ⟨ν, hν, _⟩ := exists_unique_meanMeasures P A hA
  refine ⟨ν, ?_, ?_⟩
  · intro n ε B hB
    exact ⟨measurable_empiricalMeasure_apply A n ε (hA n ε) B hB, hν n ε B hB⟩
  · intro n ε
    exact meanMeasure_isProbabilityMeasure P A n ε (ν n ε) (hν n ε)

end LogEnergyPilot.Theorem12
