import LogEnergyPilot.Theorem11.RegularizedPositivity
import LogEnergyPilot.Theorem11.MixedLogIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-! Passing the positive regularized energies to the logarithmic singular limit. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma ae_ne_diagonal_of_lintegral_lt_top (τ : Measure (ℝ × ℝ))
    (hp : (∫⁻ p, (logKernel p).toENNReal ∂τ) < ⊤) : ∀ᵐ p ∂τ, p.1 ≠ p.2 := by
  filter_upwards [ae_lt_top measurable_positiveKernel hp.ne] with p hfinite
  intro heq
  have hk : (logKernel p).toENNReal = ⊤ := by
    obtain ⟨x, y⟩ := p
    dsimp at heq
    subst y
    rw [logKernel_diagonal, EReal.toENNReal_top]
  exact hfinite.ne hk

lemma regularizedLog_abs_le {ε d R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hd : 0 < d) (hdR : d ≤ R) :
    |regularizedLog ε d| ≤ |Real.log d| + |Real.log R| := by
  have hm : 0 < max ε d := hε.trans_le (le_max_left _ _)
  have hmR : max ε d ≤ R := max_le hεR hdR
  have hl := Real.log_le_log hm hmR
  have hratio : d / max ε d ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
  have hlow : -Real.log R ≤ regularizedLog ε d := by
    unfold regularizedLog
    linarith only [hl, hratio]
  have hupp := regularizedLog_le_log hε hd
  apply abs_le.mpr
  constructor
  · linarith only [hlow, le_abs_self (Real.log R), abs_nonneg (Real.log d)]
  · linarith only [hupp, neg_le_abs (Real.log d), abs_nonneg (Real.log R)]

lemma tendsto_integral_regularizedLog (τ : Measure (ℝ × ℝ)) [IsFiniteMeasure τ]
    {R : ℝ} (hR : 0 < R) (hdist : ∀ᵐ p ∂τ, |p.1 - p.2| ≤ R)
    (hdiag : ∀ᵐ p ∂τ, p.1 ≠ p.2)
    (hi : Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) τ) :
    Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ,
      regularizedLog (R / ((n : ℝ) + 1)) |p.1 - p.2| ∂τ) atTop
      (𝓝 (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂τ)) := by
  have hε (n : ℕ) : 0 < R / ((n : ℝ) + 1) := div_pos hR (by positivity)
  have hεR (n : ℕ) : R / ((n : ℝ) + 1) ≤ R :=
    div_le_self hR.le (by linarith only [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)])
  have ht : Tendsto (fun n : ℕ => R / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ℝ => |-Real.log (p.1 - p.2)| + |Real.log R|)
  · intro n
    exact ((continuous_regularizedLog (hε n)).comp (by fun_prop)).aestronglyMeasurable
  · exact hi.abs.add (integrable_const _)
  · intro n
    filter_upwards [hdist, hdiag] with p hp hne
    rw [Real.norm_eq_abs, abs_neg, ← Real.log_abs]
    exact regularizedLog_abs_le (hε n) (hεR n) (abs_pos.mpr (sub_ne_zero.mpr hne)) hp
  · filter_upwards [hdiag] with p hne
    have hp : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hevent : ∀ᶠ n : ℕ in atTop, R / ((n : ℝ) + 1) ≤ |p.1 - p.2| :=
      (ht.eventually (gt_mem_nhds hp)).mono (fun _ h => h.le)
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with n hn
    rw [regularizedLog_eq_of_pos hp hn, Real.log_abs]

lemma log_energy_nonneg_of_integrable (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 < C)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-C) C) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-C) C)
    (hdμμ : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2)
    (hdνν : ∀ᵐ p ∂(ν.prod ν), p.1 ≠ p.2)
    (hdμν : ∀ᵐ p ∂(μ.prod ν), p.1 ≠ p.2)
    (hiμμ : Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) (μ.prod μ))
    (hiνν : Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) (ν.prod ν))
    (hiμν : Integrable (fun p : ℝ × ℝ => -Real.log (p.1 - p.2)) (μ.prod ν)) :
    0 ≤ (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod ν)) := by
  have hclip (ξ η : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
      (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (-C) C) (hη : ∀ᵐ x ∂η, x ∈ Icc (-C) C) :
      ∀ᵐ p ∂(ξ.prod η), clip C p.1 = p.1 ∧ clip C p.2 = p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hξ,
      Measure.quasiMeasurePreserving_snd.ae hη] with p hp hq
    exact ⟨clip_eq_of_mem hp, clip_eq_of_mem hq⟩
  have hb (ξ η : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
      (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (-C) C) (hη : ∀ᵐ x ∂η, x ∈ Icc (-C) C) :
      ∀ᵐ p ∂(ξ.prod η), |p.1 - p.2| ≤ 2 * C := by
    filter_upwards [hclip ξ η hξ hη] with p hp
    rw [← hp.1, ← hp.2]
    exact clip_distance_le hC.le _ _
  have heq (ξ η : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
      (hξ : ∀ᵐ x ∂ξ, x ∈ Icc (-C) C) (hη : ∀ᵐ x ∂η, x ∈ Icc (-C) C) (ε : ℝ) :
      (∫ p : ℝ × ℝ, regularizedLog ε |clip C p.1 - clip C p.2| ∂(ξ.prod η)) =
      ∫ p : ℝ × ℝ, regularizedLog ε |p.1 - p.2| ∂(ξ.prod η) := by
    apply integral_congr_ae
    filter_upwards [hclip ξ η hξ hη] with p hp
    rw [hp.1, hp.2]
  have hR : 0 < 2 * C := by positivity
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hlim := ((tendsto_integral_regularizedLog (μ.prod μ) hR (hb μ μ hμ hμ) hdμμ hiμμ).add
    (tendsto_integral_regularizedLog (ν.prod ν) hR (hb ν ν hν hν) hdνν hiνν)).sub
    (htwo.mul (tendsto_integral_regularizedLog (μ.prod ν) hR (hb μ ν hμ hν) hdμν hiμν))
  apply ge_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro n
  have hε : 0 < 2 * C / ((n : ℝ) + 1) := div_pos hR (by positivity)
  have hεR : 2 * C / ((n : ℝ) + 1) ≤ 2 * C := div_le_self hR.le (by linarith only [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)])
  have h := regularized_energy_nonneg μ ν hC hε hεR
  rw [heq μ μ hμ hμ, heq ν ν hν hν, heq μ ν hμ hν] at h
  exact h

lemma integrable_continuous_of_compact (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : Set ℝ) (hK : IsCompact K) (hnull : μ Kᶜ = 0) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f μ := by
  have hi : IntegrableOn f K μ := hf.continuousOn.integrableOn_compact hK
  have hae : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact hnull
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi

/-- Positivity of logarithmic energy for the zero-mass difference of two
compactly supported probabilities with bounded Lebesgue densities. -/
lemma log_energy_nonneg_compact_density (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (K L : Set ℝ) (hK : IsCompact K) (hL : IsCompact L)
    (hμK : μ Kᶜ = 0) (hνL : ν Lᶜ = 0) (f g : ℝ → ℝ≥0∞) (M N : ℝ≥0)
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hμ : μ = volume.withDensity f) (hν : ν = volume.withDensity g)
    (hfb : ∀ᵐ x ∂volume, f x ≤ (M : ℝ≥0∞))
    (hgb : ∀ᵐ x ∂volume, g x ≤ (N : ℝ≥0∞)) :
    0 ≤ (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod ν)) := by
  obtain ⟨C, hC, hbound⟩ := (hK.union hL).isBounded.subset_closedBall_lt 0 (0 : ℝ)
  have hμae : ∀ᵐ x ∂μ, x ∈ Icc (-C) C := by
    have hae : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact hμK
    filter_upwards [hae] with x hx
    have hb := hbound (mem_union_left L hx)
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, mem_Icc] using hb
  have hνae : ∀ᵐ x ∂ν, x ∈ Icc (-C) C := by
    have hae : ∀ᵐ x ∂ν, x ∈ L := by rw [ae_iff]; exact hνL
    filter_upwards [hae] with x hx
    have hb := hbound (mem_union_right K hx)
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, mem_Icc] using hb
  have hμ₂ : Integrable (fun x : ℝ => x ^ 2) μ :=
    integrable_continuous_of_compact μ K hK hμK _ (by fun_prop)
  have hν₂ : Integrable (fun x : ℝ => x ^ 2) ν :=
    integrable_continuous_of_compact ν L hL hνL _ (by fun_prop)
  have hM : 2 * (M : ℝ≥0∞) < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top
  have hN : 2 * (N : ℝ≥0∞) < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top
  exact log_energy_nonneg_of_integrable μ ν hC hμae hνae
    (ae_ne_diagonal_of_lintegral_lt_top _ ((mixed_positive_integral_le μ μ f M hf hμ hfb).trans_lt hM))
    (ae_ne_diagonal_of_lintegral_lt_top _ ((mixed_positive_integral_le ν ν g N hg hν hgb).trans_lt hN))
    (ae_ne_diagonal_of_lintegral_lt_top _ ((mixed_positive_integral_le μ ν g N hg hν hgb).trans_lt hN))
    (integrable_mixed_real_log μ μ f M hf hμ hfb hμ₂ hμ₂)
    (integrable_mixed_real_log ν ν g N hg hν hgb hν₂ hν₂)
    (integrable_mixed_real_log μ ν g N hg hν hgb hμ₂ hν₂)

end LogEnergyPilot.Theorem11
