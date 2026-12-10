import LogEnergyPilot.Theorem12.EnergyEstimates
import LogEnergyPilot.LocalSingularity
import Mathlib.MeasureTheory.Group.LIntegral

/-! Complex finite logarithmic energy via a coarse rectangular majorant.
The bound 4M is sufficient for finiteness and keeps the exact infinite singularity. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

def localSingularity (z : ℂ) : ℝ≥0∞ :=
  (-ENNReal.log (ENNReal.ofReal ‖z‖)).toENNReal

lemma measurable_localSingularity : Measurable localSingularity := by
  unfold localSingularity
  exact ((ENNReal.measurable_ofReal.comp measurable_norm).ennreal_log.neg).ereal_toENNReal

lemma localSingularity_rectangle (z : ℂ) :
    localSingularity z ≤ LogEnergyPilot.localSingularity z.re *
      (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) z.im := by
  by_cases him : z.im ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem him, mul_one]
    change (-ENNReal.log (ENNReal.ofReal ‖z‖)).toENNReal ≤
      (-ENNReal.log (ENNReal.ofReal |z.re|)).toENNReal
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr
      (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm z))))
  · rw [indicator_of_notMem him, mul_zero]
    have hi : 1 < |z.im| := lt_of_not_ge (fun h => him (abs_le.mp h))
    have hz : 1 < ‖z‖ := hi.trans_le (Complex.abs_im_le_norm z)
    rw [localSingularity, ENNReal.log_ofReal_of_pos (lt_trans (by norm_num) hz),
      ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (Real.log_nonneg hz.le))]

lemma lintegral_localSingularity_le : (∫⁻ z : ℂ, localSingularity z) ≤ 4 := by
  have ht := Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun z : ℂ => LogEnergyPilot.localSingularity z.re *
      (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) z.im)
  calc
    _ ≤ ∫⁻ z : ℂ, LogEnergyPilot.localSingularity z.re *
        (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) z.im :=
      lintegral_mono localSingularity_rectangle
    _ = ∫⁻ p : ℝ × ℝ, LogEnergyPilot.localSingularity p.1 *
        (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) p.2 := by
      simpa only [Complex.measurableEquivRealProd_symm_apply] using ht.symm
    _ = (∫⁻ x : ℝ, LogEnergyPilot.localSingularity x) *
        ∫⁻ y : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) y :=
      lintegral_prod_mul LogEnergyPilot.measurable_localSingularity.aemeasurable
        (measurable_const.indicator measurableSet_Icc).aemeasurable
    _ = 4 := by
      rw [LogEnergyPilot.lintegral_localSingularity, lintegral_indicator_const measurableSet_Icc,
        Real.volume_Icc]
      norm_num

lemma lintegral_localSingularity_sub_le (z : ℂ) :
    (∫⁻ w : ℂ, localSingularity (z - w)) ≤ 4 := by
  calc
    _ = ∫⁻ w : ℂ, localSingularity (w - z) := by
      apply lintegral_congr
      intro w
      unfold localSingularity
      rw [norm_sub_rev]
    _ = ∫⁻ u : ℂ, localSingularity u := lintegral_sub_right_eq_self localSingularity z
    _ ≤ _ := lintegral_localSingularity_le

lemma positiveEnergy_le (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (f : ℂ → ℝ≥0∞) (M : ℝ≥0) (hf : AEMeasurable f (volume : Measure ℂ))
    (hμ : μ = (volume : Measure ℂ).withDensity f)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (M : ℝ≥0∞)) :
    positiveEnergy μ ≤ 4 * (M : ℝ≥0∞) := by
  unfold positiveEnergy
  rw [lintegral_prod _ measurable_positiveKernel.aemeasurable]
  calc
    _ ≤ ∫⁻ _z : ℂ, 4 * (M : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro z
      change (∫⁻ w, localSingularity (z - w) ∂μ) ≤ _
      have hg : Measurable (fun w : ℂ => localSingularity (z - w)) :=
        measurable_localSingularity.comp (measurable_const.sub measurable_id)
      rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hf hg.aemeasurable]
      calc
        _ ≤ ∫⁻ w : ℂ, (M : ℝ≥0∞) * localSingularity (z - w) := by
          apply lintegral_mono_ae
          filter_upwards [hb] with w hw
          exact mul_le_mul_right' hw _
        _ = (M : ℝ≥0∞) * ∫⁻ w : ℂ, localSingularity (z - w) := lintegral_const_mul _ hg
        _ ≤ _ := by
          simpa only [mul_comm] using mul_le_mul_left' (lintegral_localSingularity_sub_le z) (M : ℝ≥0∞)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Complex counterpart of the Section 2 finiteness estimate, with a coarse constant. -/
theorem finite_logarithmic_energy (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (f : ℂ → ℝ≥0∞) (M : ℝ≥0) (hf : AEMeasurable f (volume : Measure ℂ))
    (hμ : μ = (volume : Measure ℂ).withDensity f)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (M : ℝ≥0∞))
    (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ) :
    positiveEnergy μ ≤ 4 * (M : ℝ≥0∞) ∧
    negativeEnergy μ ≤ ENNReal.ofReal (∫ z, ‖z‖ ^ 2 ∂μ) ∧
    (∫⁻ p, (logKernel p).toENNReal + (-logKernel p).toENNReal ∂(μ.prod μ)) < ⊤ ∧
    ∃ e : ℝ, (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) = (e : EReal) := by
  have hp := positiveEnergy_le μ f M hf hμ hb
  have hn := negativeEnergy_le μ hm2
  have hpfin : positiveEnergy μ < ⊤ :=
    hp.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
  have hnfin : negativeEnergy μ < ⊤ := hn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hp, hn, ?_, ?_⟩
  · rw [lintegral_add_left' measurable_positiveKernel.aemeasurable]
    exact ENNReal.add_lt_top.mpr ⟨hpfin, hnfin⟩
  · refine ⟨(positiveEnergy μ).toReal - (negativeEnergy μ).toReal, ?_⟩
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal hpfin.ne, EReal.coe_ennreal_toReal hnfin.ne]

end LogEnergyPilot.Theorem12
