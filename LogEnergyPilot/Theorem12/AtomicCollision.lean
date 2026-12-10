import LogEnergyPilot.Theorem12.EnergyCutoffUpper

/-! Collision probability and the close-pair mass of a finitely supported law. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

def collisionProbability (μ : Measure ℂ) : ℝ≥0∞ :=
  (μ.prod μ) {p : ℂ × ℂ | p.1 = p.2}

lemma collisionProbability_le_one (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    collisionProbability μ ≤ 1 := prob_le_one

lemma collisionProbability_eq_sum (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (K : Set ℂ) (hK : K.Finite) (hsupport : μ Kᶜ = 0) :
    collisionProbability μ = ∑ z ∈ hK.toFinset, (μ {z}) ^ 2 := by
  letI : Fintype K := hK.fintype
  let D : K → Set (ℂ × ℂ) := fun z => {z.val} ×ˢ {z.val}
  have hdisj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    apply Set.disjoint_prod.mpr
    left
    exact Set.disjoint_singleton.mpr (fun h => hij (Subtype.ext h))
  have hae : ∀ᵐ z ∂μ, z ∈ K := by
    exact (ae_iff).mpr hsupport
  have heq : {p : ℂ × ℂ | p.1 = p.2} =ᵐ[μ.prod μ] ⋃ z, D z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae, Measure.quasiMeasurePreserving_snd.ae hae] with p hp hq
    apply propext
    change (p.1 = p.2) ↔ p ∈ ⋃ z, D z
    simp only [mem_iUnion, D, mem_prod, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨p.1, hp⟩, rfl, h.symm⟩
    · rintro ⟨z, hz, hw⟩
      exact hz.trans hw.symm
  rw [collisionProbability, measure_congr heq,
    measure_iUnion hdisj (fun z => (measurableSet_singleton (z : ℂ)).prod (measurableSet_singleton (z : ℂ))), tsum_fintype]
  simp only [D, Measure.prod_prod, ← pow_two]
  exact (Finset.sum_subtype hK.toFinset (fun z => hK.mem_toFinset) (fun z => μ {z} ^ 2)).symm

lemma finite_positive_cutoff (S : Set ℝ) (hS : S.Finite) (hpos : ∀ x ∈ S, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ S, δ < x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | @insert a S ha hS ih =>
    obtain ⟨δ, hδ, hδone, hδS⟩ := ih (fun x hx => hpos x (mem_insert_of_mem a hx))
    have ha0 := hpos a (mem_insert a S)
    refine ⟨min δ (a / 2), lt_min hδ (by linarith only [ha0]),
      (min_le_left _ _).trans_lt hδone, ?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact (min_le_right _ _).trans_lt (by linarith only [ha0])
    · exact (min_le_left _ _).trans_lt (hδS x hx)

lemma finite_support_separating_cutoff (K : Set ℂ) (hK : K.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z ∈ K, ∀ w ∈ K, z ≠ w → δ < ‖z - w‖ := by
  let S : Set ℝ := (fun p : ℂ × ℂ => ‖p.1 - p.2‖) '' K.offDiag
  have hS : S.Finite := hK.offDiag.image _
  obtain ⟨δ, hδ, hδone, hsep⟩ := finite_positive_cutoff S hS (by
    rintro x ⟨⟨z, w⟩, hp, rfl⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hp.2.2))
  exact ⟨δ, hδ, hδone, fun z hz w hw hzw => hsep _ ⟨(z, w), ⟨hz, hw, hzw⟩, rfl⟩⟩

lemma closePairSet_measure_eq_collision (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (K : Set ℂ) (hsupport : μ Kᶜ = 0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsep : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → δ < ‖z - w‖) :
    (μ.prod μ) (closePairSet δ) = collisionProbability μ := by
  have hae : ∀ᵐ z ∂μ, z ∈ K := by
    exact (ae_iff).mpr hsupport
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae, Measure.quasiMeasurePreserving_snd.ae hae] with p hp hq
  apply propext
  change (‖p.1 - p.2‖ ≤ δ) ↔ p.1 = p.2
  constructor
  · intro h
    by_contra hne
    exact (not_lt_of_ge h) (hsep p.1 hp p.2 hq hne)
  · intro h
    simpa only [h, sub_self, norm_zero] using hδ

end LogEnergyPilot.Theorem12
