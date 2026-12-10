import LogEnergyPilot.Theorem12.LogScaleUpper
import LogEnergyPilot.Theorem12.MeanMoments

/-! The general source spectral-energy upper bound, equation (11). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma spectralDensity_uniform_small_noise (n : ℕ+) (ε : NoiseScale) (hε : ε.val ≤ 1) :
    ENNReal.ofReal ((n : ℝ) ^ 2 * (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2)) ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 / Real.pi) / ENNReal.ofReal (ε.val ^ 2) := by
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ε.property)]
  apply ENNReal.ofReal_le_ofReal
  have hs : ε.val ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ ε.property.le zero_le_one).mpr hε
  calc
    _ ≤ (2 * (n : ℝ) ^ 2) / (Real.pi * ε.val ^ 2) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg Real.pi_pos.le (sq_nonneg _))
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add_left hs 1) (sq_nonneg (n : ℝ))]
    _ = _ := by ring

/-- Equation (11), as eventual bounds with every strictly larger coefficient.
All weak-limit, density and moment inputs are proved from the source laws. -/
theorem meanSpectral_freeEnergy_atomic_upper {Ω : Type*} [MeasurableSpace Ω]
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
    (e : NoiseScale → ℝ)
    (he : ∀ ε, (positiveEnergy (ν ε) : EReal) - (negativeEnergy (ν ε) : EReal) = (e ε : EReal))
    (b : ℝ) (hb : (collisionProbability (zeroNoiseSpectralMeasure n)).toReal < b) :
    ∀ᶠ ε in noiseZeroFilter,
      ((∫ z : ℂ, ‖z‖ ^ 2 ∂ν ε) + e ε) / Real.log (1 / ε.val) < b := by
  obtain ⟨⟨q, hq, hlim⟩, hfinite⟩ :=
    meanSpectralMeasure_weak_zero_noise P X G A hX hG hind hlX hlG n hA hiA hlA ν hν
  let C : ℝ≥0 := ⟨2 * (n : ℝ) ^ 2 / Real.pi, by positivity⟩
  have hdensity (ε : NoiseScale) (hε : ε.val < 1) : ∃ f : ℂ → ℝ≥0∞,
      AEMeasurable f (volume : Measure ℂ) ∧ (q ε : Measure ℂ) = (volume : Measure ℂ).withDensity f ∧
      ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2) := by
    obtain ⟨f, hf, hμ, hfbound⟩ := meanMeasure_bounded_density P X G A hX hG hind hlX hlG
      n ε (hA ε) (hiA ε) (hlA ε) (ν ε) (hν ε)
    refine ⟨f, hf.aemeasurable, (hq ε).trans hμ, Eventually.of_forall (fun z => ?_)⟩
    have hC : ENNReal.ofReal (2 * (n : ℝ) ^ 2 / Real.pi) = (C : ℝ≥0∞) := by
      change ENNReal.ofReal (C : ℝ) = (C : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    simpa only [hC] using (hfbound z).trans (spectralDensity_uniform_small_noise n ε hε.le)
  let a := ((collisionProbability (zeroNoiseSpectralMeasure n)).toReal + b) / 2
  have hca : (collisionProbability (zeroNoiseSpectralMeasure n)).toReal < a := by dsimp [a]; linarith only [hb]
  have hab : a < b := by dsimp [a]; linarith only [hb]
  have heq (ε : NoiseScale) (_hε : ε.val < 1) :
      (positiveEnergy (q ε : Measure ℂ) : EReal) - (negativeEnergy (q ε : Measure ℂ) : EReal) = (e ε : EReal) := by
    simpa only [hq] using he ε
  have hu := logarithmic_energy_atomic_limit_upper q (zeroNoiseSpectralProbability n) hlim hfinite C hdensity e heq a hca
  have hm := (log_inv_noise_tendsto_atTop.const_div_atTop ((n : ℝ) ^ 3)).eventually_lt_const (sub_pos.mpr hab)
  filter_upwards [hu, hm, log_inv_noise_tendsto_atTop.eventually_gt_atTop 0] with ε hu hm hL
  have hmoment := (meanMeasure_moments_of_entry_laws P X G A hX hG hind hlX hlG
    n ε (hA ε) (hlA ε) (ν ε) (hν ε)).2
  rw [add_div]
  exact (add_le_add_right (div_le_div_of_nonneg_right hmoment hL.le) _).trans_lt
    (by linarith only [hu, hm])

end LogEnergyPilot.Theorem12
