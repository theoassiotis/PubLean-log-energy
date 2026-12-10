import LogEnergyPilot.Theorem12.LowerAsymptotic

/-! One positive noise threshold for the strict dimension-two/dimension-three comparison. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

theorem meanSpectral_eventual_strict_comparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (hA : ∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hiA : ∀ (n : ℕ+) (ε : NoiseScale), iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) => fun ω => A n ε ω ij.1 ij.2) P)
    (hlA : ∀ (n : ℕ+) (ε : NoiseScale) (ij : Fin (n : ℕ) × Fin (n : ℕ)), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : ℕ+ → NoiseScale → Measure ℂ)
    (hν : ∀ (n : ℕ+) (ε : NoiseScale) (B : Set ℂ), MeasurableSet B →
      ν n ε B = ∫⁻ ω, empiricalMeasure A n ε ω B ∂P)
    (e : ℕ+ → NoiseScale → ℝ)
    (he : ∀ n ε, (positiveEnergy (ν n ε) : EReal) - (negativeEnergy (ν n ε) : EReal) = (e n ε : EReal)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : NoiseScale, ε.val < ε₀ →
      (∫ z : ℂ, ‖z‖ ^ 2 ∂ν 2 ε) + e 2 ε < (∫ z : ℂ, ‖z‖ ^ 2 ∂ν 3 ε) + e 3 ε := by
  have hu := meanSpectral_freeEnergy_atomic_upper P X G A hX hG hind hlX hlG 2
    (hA 2) (hiA 2) (hlA 2) (ν 2) (hν 2) (e 2) (he 2) (590 / 1152)
    (collision_zeroNoise_two_upper.trans_lt (by norm_num))
  have hl := meanSpectral_freeEnergy_three_lower P X G A hX hG hind hlX hlG
    (hA 3) (hiA 3) (hlA 3) (ν 3) (hν 3) (e 3) (he 3) (590 / 1152) (by norm_num)
  have hev : ∀ᶠ ε in noiseZeroFilter,
      (∫ z : ℂ, ‖z‖ ^ 2 ∂ν 2 ε) + e 2 ε < (∫ z : ℂ, ‖z‖ ^ 2 ∂ν 3 ε) + e 3 ε := by
    filter_upwards [hu, hl, log_inv_noise_tendsto_atTop.eventually_gt_atTop 0] with ε hu hl hL
    exact (div_lt_div_iff_of_pos_right hL).mp (hu.trans hl)
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  apply hsub
  apply hball
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ε.property] using hε

end LogEnergyPilot.Theorem12
