import LogEnergyPilot.Theorem12.Model

/-! Empirical complex spectral measures retain every algebraic root and total mass one. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma card_roots_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    A.charpoly.roots.card = Fintype.card ι := by
  simpa only [Matrix.charpoly_natDegree_eq_dim] using
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly))

lemma sum_dirac_multiset_apply (s : Multiset ℂ) (B : Set ℂ) (hB : MeasurableSet B) :
    (s.map (fun z => Measure.dirac z)).sum B =
      (s.map (fun z => B.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Measure.add_apply, Measure.dirac_apply' _ hB, ih]
    rfl

lemma sum_dirac_multiset_univ (s : Multiset ℂ) :
    (s.map (fun z => Measure.dirac z)).sum Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Measure.add_apply, measure_univ,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, ih, add_comm]

lemma empiricalMeasure_apply {Ω : Type*} (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (ω : Ω) (B : Set ℂ) (hB : MeasurableSet B) :
    empiricalMeasure A n ε ω B = (n : ℝ≥0∞)⁻¹ *
      (((normalizedMatrix A n ε ω).charpoly.roots).map
        (fun z => B.indicator (fun _ : ℂ => (1 : ℝ≥0∞)) z)).sum := by
  rw [empiricalMeasure, Measure.smul_apply, smul_eq_mul, sum_dirac_multiset_apply _ B hB]

lemma empiricalMeasure_isProbabilityMeasure {Ω : Type*} (A : MatrixFamily Ω)
    (n : ℕ+) (ε : NoiseScale) (ω : Ω) : IsProbabilityMeasure (empiricalMeasure A n ε ω) := by
  constructor
  rw [empiricalMeasure, Measure.smul_apply, smul_eq_mul, sum_dirac_multiset_univ, card_roots_charpoly]
  simp only [Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast n.pos.ne') (by simp)

end LogEnergyPilot.Theorem12
