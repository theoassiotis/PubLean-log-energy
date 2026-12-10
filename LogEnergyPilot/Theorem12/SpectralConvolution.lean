import LogEnergyPilot.Theorem12.CanonicalShift
import LogEnergyPilot.Theorem12.SpectralAveraging

/-! The actual expected spectral law is a convolution at the precise source scale. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The probability space for one source matrix, with independent full arrays. -/
def canonicalArrayMeasure (n : ℕ+) :=
  (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure)).prod
    (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure))

instance canonicalArrayMeasure_isProbabilityMeasure (n : ℕ+) :
    IsProbabilityMeasure (canonicalArrayMeasure n) := by unfold canonicalArrayMeasure; infer_instance

lemma ginibreScalar_canonical_law (n : ℕ+) :
    Measure.map (fun p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) =>
      ginibreScalar n p.2) (canonicalArrayMeasure n) = gaussianMeasure := by
  change Measure.map (ginibreScalar n ∘ Prod.snd) _ = _
  rw [← Measure.map_map (measurable_ginibreScalar n) measurable_snd,
    canonicalArrayMeasure, Measure.map_snd_prod, measure_univ, one_smul, ginibreScalar_law]

lemma canonicalResidualMatrix_indep_scalar (n : ℕ+) (ε : NoiseScale) :
    IndepFun (canonicalResidualMatrix n ε)
      (fun p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) =>
        ginibreScalar n p.2) (canonicalArrayMeasure n) := by
  let F : (((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ)) →
      Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ := fun q i j =>
    ((q.2 (i, j) : ℂ) + (ε.val : ℂ) * q.1 (i, j)) /
      ((Real.sqrt (1 + ε.val ^ 2) : ℂ) * (Real.sqrt (n : ℝ) : ℂ))
  have hF : Measurable F := by fun_prop
  exact ((ginibreScalar_indep_residual_bernoulli n).comp measurable_id hF).symm

lemma canonicalNormalizedMatrix_law_shift (n : ℕ+) (ε : NoiseScale) :
    Measure.map (canonicalNormalizedMatrix n ε) (canonicalArrayMeasure n) =
      Measure.map (fun p : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ × ℂ =>
        p.1 + Matrix.scalar (Fin (n : ℕ)) (spectralNoiseScale n ε • p.2))
        ((Measure.map (canonicalResidualMatrix n ε) (canonicalArrayMeasure n)).prod gaussianMeasure) := by
  let Z := fun p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) => ginibreScalar n p.2
  have hZ : Measurable Z := (measurable_ginibreScalar n).comp measurable_snd
  have hM := measurable_canonicalResidualMatrix n ε
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hM.aemeasurable hZ.aemeasurable).mp
    (canonicalResidualMatrix_indep_scalar n ε)
  calc
    _ = Measure.map (fun p : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ × ℂ =>
        p.1 + Matrix.scalar (Fin (n : ℕ)) (spectralNoiseScale n ε • p.2))
        (Measure.map (fun p => (canonicalResidualMatrix n ε p, Z p)) (canonicalArrayMeasure n)) := by
      rw [Measure.map_map (measurable_matrix_scalar_shift n _) (hM.prodMk hZ)]
      congr 1
      funext p
      simpa only [Function.comp_apply, Z, Complex.real_smul] using canonicalNormalizedMatrix_eq_shift n ε p
    _ = _ := by rw [hjoint, ginibreScalar_canonical_law]

/-- Convolution identification from the source hypotheses, including matrix-entry independence. -/
theorem meanMeasure_gaussian_convolution {Ω : Type*} [MeasurableSpace Ω]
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
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ ν = gaussianSmoothing μ (spectralNoiseScale n ε) := by
  let Q := Measure.map (canonicalResidualMatrix n ε) (canonicalArrayMeasure n)
  letI : IsProbabilityMeasure Q :=
    Measure.isProbabilityMeasure_map (measurable_canonicalResidualMatrix n ε).aemeasurable
  refine ⟨matrixSpectralLaw n Q, inferInstance, ?_⟩
  rw [meanMeasure_eq_matrixSpectralLaw P A n ε hA ν hν,
    normalizedMatrix_law_canonical P X G A hX hG hind hlX hlG n ε hA hiA hlA]
  change matrixSpectralLaw n (Measure.map (canonicalNormalizedMatrix n ε) (canonicalArrayMeasure n)) = _
  rw [canonicalNormalizedMatrix_law_shift, matrixSpectralLaw_gaussian_shift]

/-- The Section 4 density bound (9), for the actual source mean law. -/
theorem meanMeasure_bounded_density {Ω : Type*} [MeasurableSpace Ω]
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
    ∃ f : ℂ → ℝ≥0∞, Measurable f ∧ ν = (volume : Measure ℂ).withDensity f ∧
      ∀ z, f z ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2)) := by
  obtain ⟨μ, hμ, heq⟩ := meanMeasure_gaussian_convolution P X G A hX hG hind hlX hlG n ε hA hiA hlA ν hν
  letI := hμ
  refine ⟨smoothingDensity μ (spectralNoiseScale n ε), measurable_smoothingDensity _ _, ?_, ?_⟩
  · rw [heq, gaussianSmoothing_withDensity μ _ (spectralNoiseScale_pos n ε).ne']
  · intro z
    simpa only [spectralNoiseScale_density_bound] using smoothingDensity_le μ (spectralNoiseScale n ε) z

end LogEnergyPilot.Theorem12
