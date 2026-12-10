import LogEnergyPilot.Theorem11.FiniteDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! A scalar observable that translates along a fixed direction sends a compact
Lebesgue-dominated measure to a measure with bounded density. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma lintegral_indicator_affine (B : Set ℝ) (hB : MeasurableSet B)
    (b a : ℝ) (ha : a ≠ 0) :
    (∫⁻ t : ℝ, B.indicator (fun _ => (1 : ℝ≥0∞)) (b - a * t)) =
      ENNReal.ofReal |a⁻¹| * volume B := by
  have hg : Measurable (fun s : ℝ => B.indicator (fun _ => (1 : ℝ≥0∞)) (b - s)) :=
    (measurable_const.indicator hB).comp (measurable_const.sub measurable_id)
  rw [← lintegral_map hg (measurable_const_mul a), Real.map_volume_mul_left ha,
    lintegral_smul_measure]
  rw [lintegral_sub_left_eq_self, lintegral_indicator hB, setLIntegral_one]
  rfl

lemma compact_translation_lintegral_bound {ι : Type*} [Fintype ι]
    (F : (ι → ℝ) → ℝ) (hF : Measurable F) (v : ι → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hshift : ∀ x t, F (x + t • v) = F x + a * t)
    (K : Set (ι → ℝ)) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ B : Set ℝ, MeasurableSet B →
      (∫⁻ x in K, B.indicator (fun _ => (1 : ℝ≥0∞)) (F x)) ≤ C * volume B := by
  let L : Set (ι → ℝ) := (fun p : (ι → ℝ) × ℝ => p.1 + p.2 • v) ''
    (K ×ˢ Icc (0 : ℝ) 1)
  have hL : IsCompact L := (hK.prod isCompact_Icc).image (by fun_prop)
  let R : ℝ≥0∞ := ENNReal.ofReal |a⁻¹|
  refine ⟨R * volume L, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.measure_lt_top, ?_⟩
  intro B hB
  let g : (ι → ℝ) → ℝ≥0∞ := K.indicator (fun x => B.indicator (fun _ => 1) (F x))
  have hg : Measurable g := ((measurable_const.indicator hB).comp hF).indicator hK.measurableSet
  have hsub (x : ι → ℝ) (t : ℝ) : F (x - t • v) = F x - a * t := by
    simpa only [neg_smul, mul_neg, sub_eq_add_neg] using hshift x (-t)
  have hswap : (∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x : ι → ℝ, g (x - t • v)) =
      ∫⁻ x : ι → ℝ, ∫⁻ t in Icc (0 : ℝ) 1, g (x - t • v) := by
    apply lintegral_lintegral_swap
    exact (hg.comp (show Measurable (fun p : ℝ × (ι → ℝ) => p.2 - p.1 • v) from
      (show Continuous (fun p : ℝ × (ι → ℝ) => p.2 - p.1 • v) by fun_prop).measurable)).aemeasurable
  have havg : (∫⁻ x in K, B.indicator (fun _ => (1 : ℝ≥0∞)) (F x)) =
      ∫⁻ x : ι → ℝ, ∫⁻ t in Icc (0 : ℝ) 1, g (x - t • v) := by
    rw [← hswap]
    simp_rw [lintegral_sub_right_eq_self g]
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num only [sub_zero, ENNReal.ofReal_one, mul_one]
    exact (lintegral_indicator hK.measurableSet _).symm
  rw [havg]
  calc
    _ ≤ ∫⁻ x : ι → ℝ, L.indicator (fun _ => R * volume B) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ L
      · rw [indicator_of_mem hx]
        calc
          _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
              B.indicator (fun _ => (1 : ℝ≥0∞)) (F x - a * t) := by
            apply lintegral_mono
            intro t
            by_cases hxt : x - t • v ∈ K
            · change K.indicator _ (x - t • v) ≤ _
              rw [indicator_of_mem hxt, hsub]
            · change K.indicator _ (x - t • v) ≤ _
              rw [indicator_of_notMem hxt]
              exact zero_le _
          _ ≤ ∫⁻ t : ℝ, B.indicator (fun _ => (1 : ℝ≥0∞)) (F x - a * t) :=
            lintegral_mono' Measure.restrict_le_self le_rfl
          _ = _ := lintegral_indicator_affine B hB (F x) a ha
      · rw [indicator_of_notMem hx]
        apply le_of_eq
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hnot : x - t • v ∉ K := by
          intro hk
          apply hx
          exact ⟨(x - t • v, t), ⟨hk, ht⟩, sub_add_cancel x (t • v)⟩
        exact indicator_of_notMem hnot _
    _ = (R * volume B) * volume L := lintegral_indicator_const hL.measurableSet _
    _ = _ := by ac_rfl

lemma exists_bounded_density_of_le_smul (μ : Measure ℝ) [IsFiniteMeasure μ]
    (C : ℝ≥0∞) (hC : C < ⊤) (hdom : μ ≤ C • (volume : Measure ℝ)) :
    ∃ (f : ℝ → ℝ≥0∞) (M : ℝ≥0), AEMeasurable f (volume : Measure ℝ) ∧
      μ = (volume : Measure ℝ).withDensity f ∧ (∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) := by
  have hac : μ ≪ (volume : Measure ℝ) := by
    intro B hB
    apply le_antisymm _ (zero_le _)
    calc
      μ B ≤ (C • (volume : Measure ℝ)) B := hdom B
      _ = 0 := by rw [Measure.smul_apply, hB, smul_eq_mul, mul_zero]
  refine ⟨μ.rnDeriv volume, C.toNNReal, (Measure.measurable_rnDeriv _ _).aemeasurable,
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm, ?_⟩
  rw [ENNReal.coe_toNNReal hC.ne]
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
  intro B hB _
  calc
    _ ≤ μ B := Measure.setLIntegral_rnDeriv_le B
    _ ≤ (C • (volume : Measure ℝ)) B := hdom B
    _ = _ := by rw [Measure.smul_apply, setLIntegral_const, smul_eq_mul]

end LogEnergyPilot.Theorem11
