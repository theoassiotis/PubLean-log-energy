import LogEnergyPilot.Theorem11.LogRegularization

/-! Positive triangular kernels and conditional negativity of distance on a compact interval. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- Projection onto the interval `[-C,C]`. -/
def clip (C x : ℝ) : ℝ := min C (max (-C) x)

lemma continuous_clip (C : ℝ) : Continuous (clip C) := by unfold clip; fun_prop

lemma clip_mem {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : clip C x ∈ Icc (-C) C := by
  exact ⟨le_min (by linarith only [hC]) (le_max_left _ _), min_le_left _ _⟩

lemma clip_eq_of_mem {C x : ℝ} (hx : x ∈ Icc (-C) C) : clip C x = x := by
  rw [clip, max_eq_right hx.1, min_eq_right hx.2]

lemma integrable_clip (μ : Measure ℝ) [IsFiniteMeasure μ] {C : ℝ} (hC : 0 ≤ C) :
    Integrable (clip C) μ := by
  apply (integrable_const C).mono' (continuous_clip C).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (clip_mem hC x))

lemma triangular_energy_nonneg (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C t : ℝ} (hC : 0 ≤ C) (_ht : 0 ≤ t) :
    0 ≤ (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(μ.prod ν)) := by
  let g : ℝ → ℝ → ℝ := fun s x => (Icc (clip C x) (clip C x + t)).indicator (fun _ => 1) s
  have hg : Measurable (Function.uncurry g) := by
    change Measurable (({p : ℝ × ℝ | clip C p.2 ≤ p.1 ∧ p.1 ≤ clip C p.2 + t}).indicator
      (fun _ => (1 : ℝ)))
    apply measurable_const.indicator
    exact (measurableSet_le ((continuous_clip C).measurable.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (((continuous_clip C).measurable.comp measurable_snd).add_const t))
  have hb (s x : ℝ) : |g s x| ≤ 1 := by
    dsimp only [g]
    by_cases h : s ∈ Icc (clip C x) (clip C x + t) <;>
      simp only [h, indicator_apply, ite_true, ite_false, abs_one, abs_zero, zero_le_one, le_refl]
  have heq (x y : ℝ) :
      (∫ s in Icc (-C) (C + t), g s x * g s y) = max (t - |clip C x - clip C y|) 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_window_overlap t (clip C x) (clip C y)
    · intro s hs
      have hx : s ∉ Icc (clip C x) (clip C x + t) := by
        intro hx
        exact hs ⟨(clip_mem hC x).1.trans hx.1, hx.2.trans (add_le_add_right (clip_mem hC x).2 t)⟩
      rw [show g s x = 0 from indicator_of_notMem hx _, zero_mul]
  have h := gram_energy_nonneg (volume.restrict (Icc (-C) (C + t))) μ ν g hg hb
  simp_rw [heq] at h
  exact h

lemma prefix_gram (C x y : ℝ) (hC : 0 ≤ C) :
    (∫ s in Icc (-C) C, (Icc (-C) (clip C x)).indicator (fun _ => (1 : ℝ)) s *
      (Icc (-C) (clip C y)).indicator (fun _ => (1 : ℝ)) s) =
      min (clip C x) (clip C y) + C := by
  have heq : (fun s : ℝ => (Icc (-C) (clip C x)).indicator (fun _ => (1 : ℝ)) s *
      (Icc (-C) (clip C y)).indicator (fun _ => (1 : ℝ)) s) =
      (Icc (-C) (min (clip C x) (clip C y))).indicator (fun _ => (1 : ℝ)) := by
    have hset : Icc (-C) (min (clip C x) (clip C y)) =
        Icc (-C) (clip C x) ∩ Icc (-C) (clip C y) := by
      ext s
      simp only [mem_Icc, le_min_iff, mem_inter_iff]
      tauto
    rw [hset]
    ext s
    by_cases hx : s ∈ Icc (-C) (clip C x) <;> by_cases hy : s ∈ Icc (-C) (clip C y) <;>
      simp only [hx, hy, mem_inter_iff, indicator_apply, ite_true, ite_false,
        and_self, and_false, false_and, mul_one, mul_zero]
  rw [heq, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hsub : Icc (-C) (min (clip C x) (clip C y)) ⊆ Icc (-C) C :=
    Icc_subset_Icc le_rfl ((min_le_left _ _).trans (clip_mem hC x).2)
  rw [inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (le_min (clip_mem hC x).1 (clip_mem hC y).1)]
  ring

lemma prefix_energy_nonneg (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ (∫ p : ℝ × ℝ, min (clip C p.1) (clip C p.2) + C ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, min (clip C p.1) (clip C p.2) + C ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, min (clip C p.1) (clip C p.2) + C ∂(μ.prod ν)) := by
  let g : ℝ → ℝ → ℝ := fun s x => (Icc (-C) (clip C x)).indicator (fun _ => 1) s
  have hg : Measurable (Function.uncurry g) := by
    change Measurable (({p : ℝ × ℝ | -C ≤ p.1 ∧ p.1 ≤ clip C p.2}).indicator
      (fun _ => (1 : ℝ)))
    exact measurable_const.indicator ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst ((continuous_clip C).measurable.comp measurable_snd)))
  have hb (s x : ℝ) : |g s x| ≤ 1 := by
    dsimp only [g]
    by_cases h : s ∈ Icc (-C) (clip C x) <;>
      simp only [h, indicator_apply, ite_true, ite_false, abs_one, abs_zero, zero_le_one, le_refl]
  have h := gram_energy_nonneg (volume.restrict (Icc (-C) C)) μ ν g hg hb
  dsimp only [g] at h
  simp_rw [prefix_gram C _ _ hC] at h
  exact h

lemma distance_energy_nonpos (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ} (hC : 0 ≤ C) :
    (∫ p : ℝ × ℝ, |clip C p.1 - clip C p.2| ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, |clip C p.1 - clip C p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, |clip C p.1 - clip C p.2| ∂(μ.prod ν)) ≤ 0 := by
  have hi (ξ η : Measure ℝ) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η] :
      (∫ p : ℝ × ℝ, min (clip C p.1) (clip C p.2) + C ∂(ξ.prod η)) =
      ((∫ x, clip C x ∂ξ) + (∫ y, clip C y ∂η) -
        (∫ p : ℝ × ℝ, |clip C p.1 - clip C p.2| ∂(ξ.prod η))) / 2 + C := by
    have hf := (integrable_clip ξ hC).comp_fst η
    have hg := (integrable_clip η hC).comp_snd ξ
    have heq (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hsum : Integrable (fun p : ℝ × ℝ => clip C p.1 + clip C p.2) (ξ.prod η) := hf.add hg
    have habs : Integrable (fun p : ℝ × ℝ => |clip C p.1 - clip C p.2|) (ξ.prod η) :=
      (hf.sub hg).abs
    have hmean : Integrable (fun p : ℝ × ℝ =>
        (clip C p.1 + clip C p.2 - |clip C p.1 - clip C p.2|) / 2) (ξ.prod η) :=
      (hsum.sub habs).div_const 2
    simp_rw [heq]
    rw [integral_add hmean (integrable_const C), integral_div,
      integral_sub hsum habs, integral_add hf hg, integral_fun_fst, integral_fun_snd, integral_const]
    simp only [measureReal_univ_eq_one, one_smul]
  have h := prefix_energy_nonneg μ ν hC
  rw [hi μ μ, hi ν ν, hi μ ν] at h
  linarith only [h]

end LogEnergyPilot.Theorem11
