import LogEnergyPilot.Theorem12.GaussianSmoothing
import LogEnergyPilot.Theorem12.GaussianMoments
import LogEnergyPilot.Theorem12.FiniteEnergy

/-! Gaussian convolution has finite logarithmic energy when the base law has a second moment. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma norm_add_real_smul_sq_le (z w : ℂ) (r : ℝ) :
    ‖z + r • w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * r ^ 2 * ‖w‖ ^ 2 := by
  have ht : ‖z + r • w‖ ≤ ‖z‖ + |r| * ‖w‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le z (r • w)
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have ha : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith only [hs, sq_nonneg (‖z‖ - |r| * ‖w‖), ha]

lemma integrable_gaussianSmoothing_norm_sq (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (r : ℝ) (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) (gaussianSmoothing μ r) := by
  rw [gaussianSmoothing, integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
    (by fun_prop)]
  have hdom : Integrable (fun p : ℂ × ℂ => 2 * ‖p.1‖ ^ 2 + 2 * r ^ 2 * ‖p.2‖ ^ 2)
      (μ.prod gaussianMeasure) :=
    ((hm2.comp_fst gaussianMeasure).const_mul 2).add
      (((integrable_gaussian_norm_pow 2).comp_snd μ).const_mul (2 * r ^ 2))
  apply hdom.mono' (by fun_prop)
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_add_real_smul_sq_le p.1 p.2 r

/-- All integral parts and a real energy witness for a Gaussian convolution with finite base moment. -/
theorem gaussianSmoothing_finite_energy (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (r : ℝ) (hr : r ≠ 0) (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ) :
    positiveEnergy (gaussianSmoothing μ r) < ⊤ ∧
    negativeEnergy (gaussianSmoothing μ r) < ⊤ ∧
    (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal
      ∂((gaussianSmoothing μ r).prod (gaussianSmoothing μ r))) < ⊤ ∧
    ∃ e : ℝ, (positiveEnergy (gaussianSmoothing μ r) : EReal) -
      (negativeEnergy (gaussianSmoothing μ r) : EReal) = (e : EReal) := by
  let M : ℝ≥0 := Real.toNNReal (1 / (Real.pi * r ^ 2))
  have hb : ∀ᵐ z ∂(volume : Measure ℂ), smoothingDensity μ r z ≤ (M : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun z => smoothingDensity_le μ r z)
  obtain ⟨hp, hn, hsum, he⟩ := finite_logarithmic_energy (gaussianSmoothing μ r)
    (smoothingDensity μ r) M (measurable_smoothingDensity μ r).aemeasurable
    (gaussianSmoothing_withDensity μ r hr) hb (integrable_gaussianSmoothing_norm_sq μ r hm2)
  refine ⟨hp.trans_lt ?_, hn.trans_lt ENNReal.ofReal_lt_top, hsum, he⟩
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top

end LogEnergyPilot.Theorem12
