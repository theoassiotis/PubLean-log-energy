import LogEnergyPilot.Theorem12.SmallScaleSingularity

/-! The finite-noise cutoff estimate in the proof of Section 2, Lemma 2.1.
The coarse microscopic constant is 4C; it disappears after division by log(1/ε).
The logarithmic singularity remains infinite at zero. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma localSingularity_le_log_inv_of_norm_ge (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hz : δ ≤ ‖z‖) :
    localSingularity z ≤ ENNReal.ofReal (Real.log (1 / δ)) := by
  rw [localSingularity, ENNReal.log_ofReal_of_pos (hδ.trans_le hz),
    ← EReal.coe_neg, EReal.real_coe_toENNReal]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div, Real.log_inv]
  exact neg_le_neg (Real.log_le_log hδ hz)

lemma localSingularity_scale_split (ε : NoiseScale) (z : ℂ) :
    localSingularity z ≤ ENNReal.ofReal (Real.log (1 / ε.val)) +
      scaledLocalSingularity ε z := by
  by_cases hz : z = 0
  · simp [hz, localSingularity, scaledLocalSingularity]
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hscaled : ‖ε.val⁻¹ • z‖ = ‖z‖ / ε.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ε.property]
      ring
    have hscaledpos : 0 < ‖ε.val⁻¹ • z‖ := by
      rw [hscaled]
      exact div_pos hnorm ε.property
    rw [localSingularity, scaledLocalSingularity, localSingularity,
      ENNReal.log_ofReal_of_pos hnorm, ENNReal.log_ofReal_of_pos hscaledpos,
      ← EReal.coe_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal]
    have heq : -Real.log ‖z‖ = Real.log (1 / ε.val) - Real.log ‖ε.val⁻¹ • z‖ := by
      rw [hscaled, Real.log_div hnorm.ne' ε.property.ne', one_div, Real.log_inv]
      ring
    rw [heq]
    exact ENNReal.ofReal_add_le

def closePairSet (δ : ℝ) : Set (ℂ × ℂ) := {p | ‖p.1 - p.2‖ ≤ δ}

lemma isClosed_closePairSet (δ : ℝ) : IsClosed (closePairSet δ) :=
  isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const

lemma localSingularity_cutoff (ε : NoiseScale) (δ : ℝ) (hδ : 0 < δ) (p : ℂ × ℂ) :
    localSingularity (p.1 - p.2) ≤
      (closePairSet δ).indicator (fun _ => ENNReal.ofReal (Real.log (1 / ε.val))) p +
      ENNReal.ofReal (Real.log (1 / δ)) + scaledLocalSingularity ε (p.1 - p.2) := by
  by_cases hp : p ∈ closePairSet δ
  · rw [indicator_of_mem hp]
    exact (localSingularity_scale_split ε _).trans
      (add_le_add_right (le_add_right le_rfl) _)
  · rw [indicator_of_notMem hp, zero_add]
    have hd : δ ≤ ‖p.1 - p.2‖ := le_of_lt (lt_of_not_ge hp)
    exact (localSingularity_le_log_inv_of_norm_ge _ δ hδ hd).trans (le_add_right le_rfl)

/-- Finite-ε positive-energy estimate, before the weak-limit/Portmanteau step.
No second-moment assumption is needed for this positive part. -/
theorem positiveEnergy_cutoff_upper (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : NoiseScale) (f : ℂ → ℝ≥0∞) (C : ℝ≥0)
    (hf : AEMeasurable f (volume : Measure ℂ)) (hμ : μ = (volume : Measure ℂ).withDensity f)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (δ : ℝ) (hδ : 0 < δ) :
    positiveEnergy μ ≤
      ENNReal.ofReal (Real.log (1 / ε.val)) * (μ.prod μ) (closePairSet δ) +
      ENNReal.ofReal (Real.log (1 / δ)) + 4 * (C : ℝ≥0∞) := by
  have hs := (isClosed_closePairSet δ).measurableSet
  have hi : Measurable ((closePairSet δ).indicator
      (fun _ : ℂ × ℂ => ENNReal.ofReal (Real.log (1 / ε.val)))) :=
    measurable_const.indicator hs
  calc
    positiveEnergy μ ≤ ∫⁻ p : ℂ × ℂ,
        (closePairSet δ).indicator (fun _ => ENNReal.ofReal (Real.log (1 / ε.val))) p +
        ENNReal.ofReal (Real.log (1 / δ)) + scaledLocalSingularity ε (p.1 - p.2) ∂(μ.prod μ) :=
      lintegral_mono (localSingularity_cutoff ε δ hδ)
    _ = ENNReal.ofReal (Real.log (1 / ε.val)) * (μ.prod μ) (closePairSet δ) +
        ENNReal.ofReal (Real.log (1 / δ)) +
        ∫⁻ p : ℂ × ℂ, scaledLocalSingularity ε (p.1 - p.2) ∂(μ.prod μ) := by
      rw [lintegral_add_left' (hi.add measurable_const).aemeasurable,
        lintegral_add_left' hi.aemeasurable, lintegral_indicator_const hs,
        lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_left (scaled_singularity_uniform_bound μ ε f C hf hμ hb) _

/-- Signed energy inherits the cutoff bound because its negative part is nonnegative.
The two parts remain the separately defined nonnegative integrals. -/
theorem logarithmic_energy_cutoff_upper (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : NoiseScale) (f : ℂ → ℝ≥0∞) (C : ℝ≥0)
    (hf : AEMeasurable f (volume : Measure ℂ)) (hμ : μ = (volume : Measure ℂ).withDensity f)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (δ : ℝ) (hδ : 0 < δ) :
    (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) ≤
      ((ENNReal.ofReal (Real.log (1 / ε.val)) * (μ.prod μ) (closePairSet δ) +
        ENNReal.ofReal (Real.log (1 / δ)) + 4 * (C : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
  have h := EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (positiveEnergy_cutoff_upper μ ε f C hf hμ hb δ hδ))
    (EReal.coe_ennreal_nonneg (negativeEnergy μ))
  simpa only [sub_zero] using h

end LogEnergyPilot.Theorem12
