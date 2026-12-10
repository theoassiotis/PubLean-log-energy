import LogEnergyPilot.Theorem12.MeanEnergyLower

/-! The dimension-three lower coefficient, equation (13), for the actual source laws. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma logarithmic_radius_ratio_tendsto (K : ℝ) (hK : 0 < K) :
    Tendsto (fun ε : NoiseScale => Real.log (1 / (2 * (K * ε.val))) / Real.log (1 / ε.val))
      noiseZeroFilter (𝓝 1) := by
  have heq (ε : NoiseScale) : Real.log (1 / (2 * (K * ε.val))) =
      Real.log (1 / ε.val) - Real.log (2 * K) := by
    rw [one_div, Real.log_inv, show 2 * (K * ε.val) = (2 * K) * ε.val by ring,
      Real.log_mul (mul_pos (by norm_num) hK).ne' ε.property.ne', one_div, Real.log_inv]
    ring
  have ht : Tendsto (fun ε : NoiseScale => 1 - Real.log (2 * K) / Real.log (1 / ε.val))
      noiseZeroFilter (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (log_inv_noise_tendsto_atTop.const_div_atTop (Real.log (2 * K)))
  apply ht.congr'
  filter_upwards [log_inv_noise_tendsto_atTop.eventually_gt_atTop 0] with ε hL
  rw [heq, sub_div, div_self hL.ne']

theorem meanSpectral_freeEnergy_three_lower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (hA : ∀ (ε : NoiseScale) (ij : Fin 3 × Fin 3), Measurable (fun ω => A 3 ε ω ij.1 ij.2))
    (hiA : ∀ ε : NoiseScale, iIndepFun (fun ij : Fin 3 × Fin 3 => fun ω => A 3 ε ω ij.1 ij.2) P)
    (hlA : ∀ (ε : NoiseScale) (ij : Fin 3 × Fin 3), Measure.map (fun ω => A 3 ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : NoiseScale → Measure ℂ)
    (hν : ∀ (ε : NoiseScale) (B : Set ℂ), MeasurableSet B → ν ε B = ∫⁻ ω, empiricalMeasure A 3 ε ω B ∂P)
    (e : NoiseScale → ℝ)
    (he : ∀ ε, (positiveEnergy (ν ε) : EReal) - (negativeEnergy (ν ε) : EReal) = (e ε : EReal))
    (b : ℝ) (hb : b < (595 / 1152 : ℝ)) :
    ∀ᶠ ε in noiseZeroFilter,
      b < ((∫ z : ℂ, ‖z‖ ^ 2 ∂ν ε) + e ε) / Real.log (1 / ε.val) := by
  let coeff : ℝ → ℝ := fun R => (5 / 9 : ℝ) * commonMass ^ 18 * (ginibreTruncatedMass R).toReal ^ 2
  have hc : Tendsto (fun n : ℕ => coeff (n : ℝ)) atTop (𝓝 ((5 / 9 : ℝ) * commonMass ^ 18)) := by
    simpa only [coeff, one_pow, mul_one] using
      (ginibreTruncatedMass_toReal_tendsto_one.pow 2).const_mul ((5 / 9 : ℝ) * commonMass ^ 18)
  obtain ⟨N, hN⟩ := (hc.eventually_const_lt (hb.trans_le collision_three_lower_constant)).exists
  let R : ℝ := N
  have hR : 0 ≤ R := Nat.cast_nonneg N
  have hK := clusterRadiusConstant_pos R hR
  have ht := (logarithmic_radius_ratio_tendsto (clusterRadiusConstant R) hK).const_mul (coeff R)
  simp only [mul_one] at ht
  have hev : ∀ᶠ ε in noiseZeroFilter,
      b < coeff R * (Real.log (1 / (2 * (clusterRadiusConstant R * ε.val))) / Real.log (1 / ε.val)) := by
    simpa only [mul_one] using ht.eventually_const_lt hN
  have ht8 := noiseZeroFilter_tendsto.const_mul (8 * clusterRadiusConstant R)
  have htK := noiseZeroFilter_tendsto.const_mul (clusterRadiusConstant R)
  simp only [mul_zero] at ht8 htK
  have hsmall := ht8.eventually_lt_const (norm_pos_iff.mpr commonTripleEigenvalue_ne_zero)
  have hrsmall := htK.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hev, hsmall, hrsmall, log_inv_noise_tendsto_atTop.eventually_gt_atTop 0,
    noiseZeroFilter_tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with ε hev hsmall hrsmall hL hε
  have hs : 8 * (clusterRadiusConstant R * ε.val) < ‖commonTripleEigenvalue‖ := by
    simpa only [mul_zero, mul_assoc] using hsmall
  have hrs : clusterRadiusConstant R * ε.val < 1 / 2 := by simpa only [mul_zero] using hrsmall
  have hlower := meanSpectral_freeEnergy_lower_at_radius P X G A hX hG hind hlX hlG ε
    (hA ε) (hiA ε) (hlA ε) (ν ε) (hν ε) (e ε) (he ε) R hR hε.le hs hrs
  have hdiv := div_le_div_of_nonneg_right hlower hL.le
  rw [mul_div_assoc] at hdiv
  exact hev.trans_le hdiv

end LogEnergyPilot.Theorem12
