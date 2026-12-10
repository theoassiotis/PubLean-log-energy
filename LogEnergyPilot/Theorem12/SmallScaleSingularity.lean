import LogEnergyPilot.Theorem12.FiniteEnergy
import LogEnergyPilot.Theorem12.MeasureTransforms

/-! The noise-scale singularity estimate used in Section 2, Lemma 2.1.
A coarse constant 4 replaces the sharper planar constant π/2. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

def scaledLocalSingularity (ε : NoiseScale) (z : ℂ) : ℝ≥0∞ :=
  localSingularity (ε.val⁻¹ • z)

lemma measurable_scaledLocalSingularity (ε : NoiseScale) : Measurable (scaledLocalSingularity ε) :=
  measurable_localSingularity.comp (measurable_const_smul _)

lemma lintegral_scaledLocalSingularity_le (ε : NoiseScale) :
    (∫⁻ z : ℂ, scaledLocalSingularity ε z) ≤ 4 * ENNReal.ofReal (ε.val ^ 2) := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℂ) (inv_ne_zero ε.property.ne')
  simp only [Complex.finrank_real_complex, inv_pow, inv_inv,
    abs_of_nonneg (sq_nonneg ε.val)] at hm
  unfold scaledLocalSingularity
  rw [← lintegral_map measurable_localSingularity (measurable_const_smul ε.val⁻¹), hm,
    lintegral_smul_measure, smul_eq_mul]
  exact (mul_le_mul_left' lintegral_localSingularity_le (ENNReal.ofReal (ε.val ^ 2))).trans_eq (mul_comm _ _)

lemma lintegral_scaledLocalSingularity_sub_le (ε : NoiseScale) (z : ℂ) :
    (∫⁻ w : ℂ, scaledLocalSingularity ε (z - w)) ≤ 4 * ENNReal.ofReal (ε.val ^ 2) := by
  have heq (w : ℂ) : scaledLocalSingularity ε (z - w) = scaledLocalSingularity ε (w - z) := by
    unfold scaledLocalSingularity localSingularity
    rw [norm_smul, norm_smul, norm_sub_rev]
  simp_rw [heq]
  rw [lintegral_sub_right_eq_self]
  exact lintegral_scaledLocalSingularity_le ε

/-- The ε⁻² density bound cancels the ε² singularity integral uniformly in ε. -/
theorem scaled_singularity_uniform_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : NoiseScale) (f : ℂ → ℝ≥0∞) (C : ℝ≥0)
    (hf : AEMeasurable f (volume : Measure ℂ)) (hμ : μ = (volume : Measure ℂ).withDensity f)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2)) :
    (∫⁻ p : ℂ × ℂ, scaledLocalSingularity ε (p.1 - p.2) ∂(μ.prod μ)) ≤ 4 * (C : ℝ≥0∞) := by
  have hm : Measurable (fun p : ℂ × ℂ => scaledLocalSingularity ε (p.1 - p.2)) :=
    (measurable_scaledLocalSingularity ε).comp (measurable_fst.sub measurable_snd)
  have hd : ENNReal.ofReal (ε.val ^ 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos ε.property)
  have hcancel : ((C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2)) *
      (4 * ENNReal.ofReal (ε.val ^ 2)) = 4 * (C : ℝ≥0∞) := by
    rw [div_eq_mul_inv]
    calc
      _ = 4 * (C : ℝ≥0∞) * ((ENNReal.ofReal (ε.val ^ 2))⁻¹ * ENNReal.ofReal (ε.val ^ 2)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hd ENNReal.ofReal_ne_top, mul_one]
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _z : ℂ, 4 * (C : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro z
      have hg : Measurable (fun w : ℂ => scaledLocalSingularity ε (z - w)) :=
        (measurable_scaledLocalSingularity ε).comp (measurable_const.sub measurable_id)
      change (∫⁻ w, scaledLocalSingularity ε (z - w) ∂μ) ≤ 4 * (C : ℝ≥0∞)
      rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hf hg.aemeasurable]
      calc
        _ ≤ ∫⁻ w : ℂ, ((C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2)) * scaledLocalSingularity ε (z - w) := by
          apply lintegral_mono_ae
          filter_upwards [hb] with w hw
          exact mul_le_mul_right' hw _
        _ = ((C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2)) * ∫⁻ w : ℂ, scaledLocalSingularity ε (z - w) :=
          lintegral_const_mul _ hg
        _ ≤ ((C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2)) * (4 * ENNReal.ofReal (ε.val ^ 2)) :=
          mul_le_mul_left' (lintegral_scaledLocalSingularity_sub_le ε z) _
        _ = _ := hcancel
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end LogEnergyPilot.Theorem12
