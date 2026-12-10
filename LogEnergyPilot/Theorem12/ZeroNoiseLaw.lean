import LogEnergyPilot.Theorem12.SpectralTests
import LogEnergyPilot.Theorem12.SpectralConvolution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A literal zero-noise law and continuous bounded spectral tests through zero. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BoundedContinuousFunction Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The normalized Bernoulli matrix at zero noise, separate from the positive NoiseScale carrier. -/
def zeroNoiseMatrix (n : ℕ+) (x : (Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) :
    Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ :=
  fun i j => (x (i, j) : ℂ) / (Real.sqrt (n : ℝ) : ℂ)

/-- The same literal canonical matrix formula for a real noise parameter, including zero. -/
def extendedCanonicalMatrix (n : ℕ+) (t : ℝ)
    (p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ)) :
    Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ :=
  fun i j => ((p.1 (i, j) : ℂ) + (t : ℂ) * p.2 (i, j)) /
    ((Real.sqrt (1 + t ^ 2) : ℂ) * (Real.sqrt (n : ℝ) : ℂ))

lemma measurable_zeroNoiseMatrix (n : ℕ+) : Measurable (zeroNoiseMatrix n) := by
  unfold zeroNoiseMatrix
  fun_prop

lemma measurable_extendedCanonicalMatrix (n : ℕ+) (t : ℝ) : Measurable (extendedCanonicalMatrix n t) := by
  unfold extendedCanonicalMatrix
  fun_prop

lemma continuous_extendedCanonicalMatrix (n : ℕ+)
    (p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ)) :
    Continuous (fun t : ℝ => extendedCanonicalMatrix n t p) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hs : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') hs

lemma extendedCanonicalMatrix_at_scale (n : ℕ+) (ε : NoiseScale) :
    extendedCanonicalMatrix n ε.val = canonicalNormalizedMatrix n ε := by
  funext p
  ext i j
  simp only [extendedCanonicalMatrix, canonicalNormalizedMatrix, separatedEntries, pairedEntry, div_div]

lemma extendedCanonicalMatrix_zero (n : ℕ+) :
    extendedCanonicalMatrix n 0 = zeroNoiseMatrix n ∘ Prod.fst := by
  funext p
  ext i j
  simp only [extendedCanonicalMatrix, zeroNoiseMatrix, Function.comp_apply, Complex.ofReal_zero,
    zero_mul, add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Real.sqrt_one,
    Complex.ofReal_one, one_mul]

/-- The finite-noise mean spectral law from the literal real-parameter formula. -/
def extendedMeanSpectralMeasure (n : ℕ+) (t : ℝ) : Measure ℂ :=
  matrixSpectralLaw n (Measure.map (extendedCanonicalMatrix n t) (canonicalArrayMeasure n))

/-- The source zero-noise mean law; it is not a value of the positive-noise family. -/
def zeroNoiseSpectralMeasure (n : ℕ+) : Measure ℂ :=
  matrixSpectralLaw n (Measure.map (zeroNoiseMatrix n)
    (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure)))

instance extendedMeanSpectralMeasure_isProbabilityMeasure (n : ℕ+) (t : ℝ) :
    IsProbabilityMeasure (extendedMeanSpectralMeasure n t) := by
  letI : IsProbabilityMeasure (Measure.map (extendedCanonicalMatrix n t) (canonicalArrayMeasure n)) :=
    Measure.isProbabilityMeasure_map (measurable_extendedCanonicalMatrix n t).aemeasurable
  unfold extendedMeanSpectralMeasure
  infer_instance

instance zeroNoiseSpectralMeasure_isProbabilityMeasure (n : ℕ+) :
    IsProbabilityMeasure (zeroNoiseSpectralMeasure n) := by
  letI : IsProbabilityMeasure (Measure.map (zeroNoiseMatrix n)
      (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure))) :=
    Measure.isProbabilityMeasure_map (measurable_zeroNoiseMatrix n).aemeasurable
  unfold zeroNoiseSpectralMeasure
  infer_instance

lemma extendedMeanSpectralMeasure_zero (n : ℕ+) :
    extendedMeanSpectralMeasure n 0 = zeroNoiseSpectralMeasure n := by
  rw [extendedMeanSpectralMeasure, extendedCanonicalMatrix_zero,
    ← Measure.map_map (measurable_zeroNoiseMatrix n) measurable_fst,
    canonicalArrayMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  rfl

lemma continuous_integral_extendedMeanSpectralMeasure (n : ℕ+) (φ : ℂ →ᵇ ℝ) :
    Continuous (fun t : ℝ => ∫ z, φ z ∂extendedMeanSpectralMeasure n t) := by
  have hm (t : ℝ) : AEStronglyMeasurable
      (fun p => matrixSpectralTest n φ (extendedCanonicalMatrix n t p)) (canonicalArrayMeasure n) :=
    ((continuous_matrixSpectralTest n φ φ.continuous).measurable.comp
      (measurable_extendedCanonicalMatrix n t)).aestronglyMeasurable
  have hc : Continuous (fun t : ℝ => ∫ p, matrixSpectralTest n φ (extendedCanonicalMatrix n t p)
      ∂canonicalArrayMeasure n) := by
    apply continuous_of_dominated hm
      (fun t => Filter.Eventually.of_forall (fun p => norm_matrixSpectralTest_le n φ _))
      (integrable_const ‖φ‖)
    exact Filter.Eventually.of_forall (fun p =>
      (continuous_matrixSpectralTest n φ φ.continuous).comp (continuous_extendedCanonicalMatrix n p))
  have heq (t : ℝ) : (∫ z, φ z ∂extendedMeanSpectralMeasure n t) =
      ∫ p, matrixSpectralTest n φ (extendedCanonicalMatrix n t p) ∂canonicalArrayMeasure n := by
    rw [extendedMeanSpectralMeasure, matrixSpectralLaw_integral,
      integral_map (measurable_extendedCanonicalMatrix n t).aemeasurable
        (continuous_matrixSpectralTest n φ φ.continuous).aestronglyMeasurable]
  simpa only [heq] using hc

/-- Probability-measure wrapper with the weak topology. -/
def extendedMeanSpectralProbability (n : ℕ+) (t : ℝ) : ProbabilityMeasure ℂ :=
  ⟨extendedMeanSpectralMeasure n t, inferInstance⟩

def zeroNoiseSpectralProbability (n : ℕ+) : ProbabilityMeasure ℂ :=
  ⟨zeroNoiseSpectralMeasure n, inferInstance⟩

/-- Weak convergence through zero, proved by all bounded continuous spectral tests. -/
theorem extendedMeanSpectralMeasure_tendsto_zero (n : ℕ+) :
    Tendsto (extendedMeanSpectralProbability n) (𝓝 0) (𝓝 (zeroNoiseSpectralProbability n)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  have h : Tendsto (fun t : ℝ => ∫ z, φ z ∂extendedMeanSpectralMeasure n t) (𝓝 0)
      (𝓝 (∫ z, φ z ∂extendedMeanSpectralMeasure n 0)) :=
    (continuous_integral_extendedMeanSpectralMeasure n φ).continuousAt.tendsto
  simpa only [extendedMeanSpectralProbability, zeroNoiseSpectralProbability,
    extendedMeanSpectralMeasure_zero, ProbabilityMeasure.coe_mk] using h

end LogEnergyPilot.Theorem12
