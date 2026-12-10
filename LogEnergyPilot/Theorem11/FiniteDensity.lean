import LogEnergyPilot.Theorem11.Semicircle
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite products of semicircle densities, with their literal Lebesgue density. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma lintegral_fin_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → ℝ, ∏ i, f i (x i)) = ∏ i, ∫⁻ x : ℝ, f i x := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const,
      volume_pi, Measure.pi_empty_univ, mul_one]
  | succ n ih =>
    have ht := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
        (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i))
    calc
      _ = ∫⁻ z : ℝ × (Fin n → ℝ), f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i) := by
        simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Function.comp_def, Fin.cons_zero] using ht.symm
      _ = (∫⁻ x : ℝ, f 0 x) * (∫⁻ x : Fin n → ℝ, ∏ i, f i.succ (x i)) :=
        lintegral_prod_mul (hf 0).aemeasurable
          (Finset.measurable_prod _ (fun (i : Fin n) _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable
      _ = _ := by rw [ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

lemma lintegral_finite_prod {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → ℝ, ∏ i, f i (x i)) = ∏ i, ∫⁻ x : ℝ, f i x := by
  let e := (Fintype.equivFin ι).symm
  have ht := (measurePreserving_piCongrLeft (fun _ : ι => (volume : Measure ℝ)) e).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun x : ι → ℝ => ∏ i, f i (x i))
  rw [← volume_pi] at ht
  calc
    _ = ∫⁻ x : Fin (Fintype.card ι) → ℝ, ∏ i, f (e i) (x i) := by
      simpa only [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_apply] using ht.symm
    _ = ∏ i, ∫⁻ x : ℝ, f (e i) x := lintegral_fin_prod _ (fun i => hf (e i))
    _ = _ := e.prod_comp (fun i => ∫⁻ x : ℝ, f i x)

lemma indicator_pi_prod {ι : Type*} [Fintype ι] (B : ι → Set ℝ)
    (f : ι → ℝ → ℝ≥0∞) (x : ι → ℝ) :
    (Set.pi univ B).indicator (fun z => ∏ i, f i (z i)) x =
      ∏ i, (B i).indicator (f i) (x i) := by
  classical
  by_cases hx : x ∈ Set.pi univ B
  · rw [indicator_of_mem hx]
    apply Finset.prod_congr rfl
    intro i _
    exact (indicator_of_mem (hx i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hx]
    symm
    apply Finset.prod_eq_zero_iff.mpr
    have hn : ∃ i, x i ∉ B i := by simpa only [mem_univ_pi, not_forall] using hx
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_univ i, indicator_of_notMem hi _⟩

lemma pi_semicircle_eq_withDensity {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => semicircleMeasure) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ∏ i, semicircleDensity (x i)) := by
  apply Measure.pi_eq
  intro B hB
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB), ← lintegral_indicator (MeasurableSet.univ_pi hB)]
  simp_rw [indicator_pi_prod]
  rw [lintegral_finite_prod _ (fun i => measurable_semicircleDensity.indicator (hB i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hB i), semicircleMeasure, withDensity_apply _ (hB i)]

end LogEnergyPilot.Theorem11
