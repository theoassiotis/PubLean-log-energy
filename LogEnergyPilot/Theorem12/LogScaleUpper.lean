import LogEnergyPilot.Theorem12.ClosePairLimit
import LogEnergyPilot.Theorem12.ZeroNoiseLimit

/-! The logarithmic-scale upper estimate of Section 2, Lemma 2.1.
We prove the stronger positive-part estimate; the signed energy follows separately. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma log_inv_noise_tendsto_atTop :
    Tendsto (fun ε : NoiseScale => Real.log (1 / ε.val)) noiseZeroFilter atTop := by
  have hv : Tendsto (fun ε : NoiseScale => ε.val) noiseZeroFilter (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨noiseZeroFilter_tendsto, Eventually.of_forall (fun ε => ε.property)⟩
  simpa only [Function.comp_apply, one_div, Real.log_inv] using
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hv)

lemma positiveEnergy_cutoff_upper_toReal (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ε : NoiseScale) (hε : ε.val ≤ 1) (f : ℂ → ℝ≥0∞) (C : ℝ≥0)
    (hf : AEMeasurable f (volume : Measure ℂ)) (hμ : μ = (volume : Measure ℂ).withDensity f)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) :
    positiveEnergy μ < ⊤ ∧
    (positiveEnergy μ).toReal ≤ Real.log (1 / ε.val) * ((μ.prod μ) (closePairSet δ)).toReal +
      Real.log (1 / δ) + 4 * (C : ℝ) := by
  have hL : 0 ≤ Real.log (1 / ε.val) := Real.log_nonneg ((le_div_iff₀ ε.property).mpr (by simpa using hε))
  have hD : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδone))
  have hB : 0 ≤ Real.log (1 / ε.val) * ((μ.prod μ) (closePairSet δ)).toReal +
      Real.log (1 / δ) + 4 * (C : ℝ) := by positivity
  have heq : ENNReal.ofReal (Real.log (1 / ε.val) * ((μ.prod μ) (closePairSet δ)).toReal +
      Real.log (1 / δ) + 4 * (C : ℝ)) =
      ENNReal.ofReal (Real.log (1 / ε.val)) * (μ.prod μ) (closePairSet δ) +
      ENNReal.ofReal (Real.log (1 / δ)) + 4 * (C : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) hD, ENNReal.ofReal_mul hL,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  have hp := positiveEnergy_cutoff_upper μ ε f C hf hμ hb δ hδ
  rw [← heq] at hp
  exact ⟨hp.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal hB hp⟩

/-- Lemma 2.1's upper coefficient, expressed as eventual bounds with any strict margin.
The positive part alone satisfies this bound, so no moment premise is needed here. -/
theorem positiveEnergy_atomic_limit_upper (q : NoiseScale → ProbabilityMeasure ℂ)
    (α : ProbabilityMeasure ℂ) (hlim : Tendsto q noiseZeroFilter (𝓝 α))
    (hfinite : ∃ K : Set ℂ, K.Finite ∧ (α : Measure ℂ) Kᶜ = 0) (C : ℝ≥0)
    (hdensity : ∀ ε : NoiseScale, ε.val < 1 → ∃ f : ℂ → ℝ≥0∞,
      AEMeasurable f (volume : Measure ℂ) ∧ (q ε : Measure ℂ) = (volume : Measure ℂ).withDensity f ∧
      ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (b : ℝ) (hb : (collisionProbability (α : Measure ℂ)).toReal < b) :
    ∀ᶠ ε in noiseZeroFilter,
      (positiveEnergy (q ε : Measure ℂ)).toReal / Real.log (1 / ε.val) < b := by
  let a := ((collisionProbability (α : Measure ℂ)).toReal + b) / 2
  have hca : (collisionProbability (α : Measure ℂ)).toReal < a := by dsimp [a]; linarith only [hb]
  have hab : a < b := by dsimp [a]; linarith only [hb]
  obtain ⟨δ, hδ, hδone, hmass⟩ := eventually_closePair_mass_lt noiseZeroFilter q α hlim hfinite a hca
  have herr := (log_inv_noise_tendsto_atTop.const_div_atTop (Real.log (1 / δ) + 4 * (C : ℝ))).eventually_lt_const
    (sub_pos.mpr hab)
  filter_upwards [hmass, herr, log_inv_noise_tendsto_atTop.eventually_gt_atTop 0,
    noiseZeroFilter_tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with ε hmass herr hL hε
  obtain ⟨f, hf, hμ, hbnd⟩ := hdensity ε hε
  have hu := (positiveEnergy_cutoff_upper_toReal (q ε : Measure ℂ) ε hε.le f C hf hμ hbnd δ hδ hδone.le).2
  calc
    _ ≤ (Real.log (1 / ε.val) * (((q ε : Measure ℂ).prod (q ε : Measure ℂ)) (closePairSet δ)).toReal +
        Real.log (1 / δ) + 4 * (C : ℝ)) / Real.log (1 / ε.val) :=
      div_le_div_of_nonneg_right hu hL.le
    _ = (((q ε : Measure ℂ).prod (q ε : Measure ℂ)) (closePairSet δ)).toReal +
        (Real.log (1 / δ) + 4 * (C : ℝ)) / Real.log (1 / ε.val) := by field_simp; ring
    _ < a + (b - a) := add_lt_add hmass herr
    _ = b := by ring

lemma real_energy_le_positiveEnergy_toReal (μ : Measure ℂ) (hp : positiveEnergy μ < ⊤)
    (e : ℝ) (he : (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) = (e : EReal)) :
    e ≤ (positiveEnergy μ).toReal := by
  have h := EReal.sub_le_sub (le_refl (positiveEnergy μ : EReal)) (EReal.coe_ennreal_nonneg (negativeEnergy μ))
  rw [he, sub_zero, ← EReal.coe_ennreal_toReal hp.ne] at h
  exact EReal.coe_le_coe_iff.mp h

/-- The signed-energy version, preserving both nonnegative integrals and their exact real witness. -/
theorem logarithmic_energy_atomic_limit_upper (q : NoiseScale → ProbabilityMeasure ℂ)
    (α : ProbabilityMeasure ℂ) (hlim : Tendsto q noiseZeroFilter (𝓝 α))
    (hfinite : ∃ K : Set ℂ, K.Finite ∧ (α : Measure ℂ) Kᶜ = 0) (C : ℝ≥0)
    (hdensity : ∀ ε : NoiseScale, ε.val < 1 → ∃ f : ℂ → ℝ≥0∞,
      AEMeasurable f (volume : Measure ℂ) ∧ (q ε : Measure ℂ) = (volume : Measure ℂ).withDensity f ∧
      ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (e : NoiseScale → ℝ)
    (he : ∀ ε, ε.val < 1 → (positiveEnergy (q ε : Measure ℂ) : EReal) -
      (negativeEnergy (q ε : Measure ℂ) : EReal) = (e ε : EReal))
    (b : ℝ) (hb : (collisionProbability (α : Measure ℂ)).toReal < b) :
    ∀ᶠ ε in noiseZeroFilter, e ε / Real.log (1 / ε.val) < b := by
  filter_upwards [positiveEnergy_atomic_limit_upper q α hlim hfinite C hdensity b hb,
    log_inv_noise_tendsto_atTop.eventually_gt_atTop 0,
    noiseZeroFilter_tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with ε hu hL hε
  obtain ⟨f, hf, hμ, hbnd⟩ := hdensity ε hε
  have hp := (positiveEnergy_cutoff_upper_toReal (q ε : Measure ℂ) ε hε.le f C hf hμ hbnd
    (1 / 2) (by norm_num) (by norm_num)).1
  exact (div_le_div_of_nonneg_right (real_energy_le_positiveEnergy_toReal _ hp (e ε) (he ε hε)) hL.le).trans_lt hu

/-- Section 2, Lemma 2.1, with an actual real energy witness for every 0<ε<1.
The limsup is taken in the extended reals, so no artificial boundedness convention
for real-valued limsups is needed. Finite second moments already suffice for the
signed-energy upper bound; their uniform bound is only needed for the quadratic term. -/
theorem finite_atomic_logarithmic_energy_limsup (q : NoiseScale → ProbabilityMeasure ℂ)
    (α : ProbabilityMeasure ℂ) (hlim : Tendsto q noiseZeroFilter (𝓝 α))
    (hfinite : ∃ K : Set ℂ, K.Finite ∧ (α : Measure ℂ) Kᶜ = 0) (C : ℝ≥0)
    (hdensity : ∀ ε : NoiseScale, ε.val < 1 → ∃ f : ℂ → ℝ≥0∞,
      AEMeasurable f (volume : Measure ℂ) ∧ (q ε : Measure ℂ) = (volume : Measure ℂ).withDensity f ∧
      ∀ᵐ z ∂(volume : Measure ℂ), f z ≤ (C : ℝ≥0∞) / ENNReal.ofReal (ε.val ^ 2))
    (hm2 : ∀ ε : NoiseScale, ε.val < 1 → Integrable (fun z : ℂ => ‖z‖ ^ 2) (q ε : Measure ℂ)) :
    ∃ e : NoiseScale → ℝ,
      (∀ ε : NoiseScale, ε.val < 1 → (positiveEnergy (q ε : Measure ℂ) : EReal) -
        (negativeEnergy (q ε : Measure ℂ) : EReal) = (e ε : EReal)) ∧
      noiseZeroFilter.limsup (fun ε => ((e ε / Real.log (1 / ε.val) : ℝ) : EReal)) ≤
        ((collisionProbability (α : Measure ℂ)).toReal : EReal) := by
  let e : NoiseScale → ℝ := fun ε => (positiveEnergy (q ε : Measure ℂ)).toReal -
    (negativeEnergy (q ε : Measure ℂ)).toReal
  have he (ε : NoiseScale) (hε : ε.val < 1) :
      (positiveEnergy (q ε : Measure ℂ) : EReal) - (negativeEnergy (q ε : Measure ℂ) : EReal) = (e ε : EReal) := by
    obtain ⟨f, hf, hμ, hbnd⟩ := hdensity ε hε
    have hp := (positiveEnergy_cutoff_upper_toReal (q ε : Measure ℂ) ε hε.le f C hf hμ hbnd
      (1 / 2) (by norm_num) (by norm_num)).1
    have hn := negativeEnergy_lt_top (q ε : Measure ℂ) (hm2 ε hε)
    dsimp only [e]
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal hp.ne, EReal.coe_ennreal_toReal hn.ne]
  refine ⟨e, he, ?_⟩
  apply (Filter.limsup_le_iff).mpr
  intro y hy
  obtain ⟨b, hcb, hby⟩ := EReal.exists_between_coe_real hy
  have hb := EReal.coe_lt_coe_iff.mp hcb
  exact (logarithmic_energy_atomic_limit_upper q α hlim hfinite C hdensity e he b hb).mono
    (fun ε hε => (EReal.coe_lt_coe_iff.mpr hε).trans hby)

end LogEnergyPilot.Theorem12
