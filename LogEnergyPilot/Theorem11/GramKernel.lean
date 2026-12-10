import LogEnergyPilot.Theorem11.LogIntegral

/-! Positivity of integral Gram kernels, for the logarithmic-energy comparison. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma integrable_bounded_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hbound x))

lemma integral_gram_eq (κ μ ν : Measure ℝ) [IsFiniteMeasure κ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ → ℝ → ℝ)
    (hg : Measurable (Function.uncurry g)) (hb : ∀ s x, |g s x| ≤ 1) :
    (∫ p : ℝ × ℝ, (∫ s, g s p.1 * g s p.2 ∂κ) ∂(μ.prod ν)) =
      ∫ s, (∫ x, g s x ∂μ) * (∫ y, g s y ∂ν) ∂κ := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => g p.2 p.1.1 * g p.2 p.1.2) :=
    (hg.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hg.comp (measurable_snd.prodMk measurable_fst.snd))
  have hi := integrable_bounded_one ((μ.prod ν).prod κ) _ hm (fun p => by
    rw [abs_mul]
    exact mul_le_one₀ (hb _ _) (abs_nonneg _) (hb _ _))
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  exact integral_prod_mul (g s) (g s)

lemma gram_energy_nonneg (κ μ ν : Measure ℝ) [IsFiniteMeasure κ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ → ℝ → ℝ)
    (hg : Measurable (Function.uncurry g)) (hb : ∀ s x, |g s x| ≤ 1) :
    0 ≤ (∫ p : ℝ × ℝ, (∫ s, g s p.1 * g s p.2 ∂κ) ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, (∫ s, g s p.1 * g s p.2 ∂κ) ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, (∫ s, g s p.1 * g s p.2 ∂κ) ∂(μ.prod ν)) := by
  rw [integral_gram_eq κ μ μ g hg hb, integral_gram_eq κ ν ν g hg hb,
    integral_gram_eq κ μ ν g hg hb]
  have hi (ξ η : Measure ℝ) [IsFiniteMeasure ξ] [IsFiniteMeasure η] :
      Integrable (fun s => (∫ x, g s x ∂ξ) * (∫ y, g s y ∂η)) κ := by
    have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 * g p.1 p.2.2) :=
      (hg.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (hg.comp (measurable_fst.prodMk measurable_snd.snd))
    have h := (integrable_bounded_one (κ.prod (ξ.prod η)) _ hm (fun p => by
      rw [abs_mul]
      exact mul_le_one₀ (hb _ _) (abs_nonneg _) (hb _ _))).integral_prod_left
    simpa only [integral_prod_mul] using h
  rw [← integral_add (hi μ μ) (hi ν ν), ← integral_const_mul]
  have heq := integral_sub ((hi μ μ).add (hi ν ν)) ((hi μ ν).const_mul 2)
  dsimp only [Pi.add_apply] at heq
  rw [← heq]
  apply integral_nonneg
  intro s
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.zero_apply]
  nlinarith only [sq_nonneg ((∫ x, g s x ∂μ) - (∫ x, g s x ∂ν))]

/-- The overlap of two intervals is the triangular kernel. -/
lemma integral_window_overlap (t x y : ℝ) :
    (∫ s : ℝ, (Icc x (x + t)).indicator (fun _ => (1 : ℝ)) s *
      (Icc y (y + t)).indicator (fun _ => (1 : ℝ)) s) = max (t - |x - y|) 0 := by
  have heq : (fun s : ℝ => (Icc x (x + t)).indicator (fun _ => (1 : ℝ)) s *
      (Icc y (y + t)).indicator (fun _ => (1 : ℝ)) s) =
      (Icc x (x + t) ∩ Icc y (y + t)).indicator (fun _ => (1 : ℝ)) := by
    ext s
    by_cases hx : s ∈ Icc x (x + t) <;> by_cases hy : s ∈ Icc y (y + t) <;>
      simp only [hx, hy, mem_inter_iff, indicator_apply, ite_true, ite_false,
        and_self, and_false, false_and, mul_one, mul_zero]
  rw [heq, integral_indicator (measurableSet_Icc.inter measurableSet_Icc),
    setIntegral_const, smul_eq_mul, mul_one, Icc_inter_Icc, Real.volume_real_Icc]
  congr 1
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left (add_le_add_right h t), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right (add_le_add_right h t), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end LogEnergyPilot.Theorem11
