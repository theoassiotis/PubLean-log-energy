import LogEnergyPilot.Theorem11.EigenvalueMeasurable

/-! Ordered eigenvalues under a common diagonal shift. -/

open MeasureTheory Set Polynomial
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma eigenvalues_zero_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ)
    (hB : (A - Matrix.scalar ι t).IsHermitian) (k : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ k = hA.eigenvalues₀ k - t := by
  let v : SortedSpectrum (Fintype.card ι) := ⟨hB.eigenvalues₀, hB.eigenvalues₀_antitone⟩
  let w : SortedSpectrum (Fintype.card ι) :=
    ⟨fun i => hA.eigenvalues₀ i - t, fun i j hij => sub_le_sub_right (hA.eigenvalues₀_antitone hij) t⟩
  have hp : (∏ i, (X - C (v.val i))) = ∏ i, (X - C (w.val i)) := by
    calc
      _ = (A - Matrix.scalar ι t).charpoly := (charpoly_eq_prod_eigenvalues_zero hB).symm
      _ = A.charpoly.comp (X + C t) := Matrix.charpoly_sub_scalar A t
      _ = (∏ i, (X - C (hA.eigenvalues₀ i)) : ℝ[X]).comp (X + C t) := by
        rw [charpoly_eq_prod_eigenvalues_zero hA]
      _ = _ := by
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl
        intro i _
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
          w, Polynomial.C_sub]
        ring
  have heq : spectrumEncoding _ v = spectrumEncoding _ w := by
    funext m
    have h := congrArg (Polynomial.eval (m : ℝ)) hp
    simpa only [spectrumEncoding, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using h
  have hvw := spectrumEncoding_injective _ heq
  exact congrFun (congrArg Subtype.val hvw) k

lemma eigenvalues_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ)
    (hB : (A - Matrix.scalar ι t).IsHermitian) (k : ι) :
    hB.eigenvalues k = hA.eigenvalues k - t :=
  eigenvalues_zero_sub_scalar hA t hB _

lemma eigenvalues_add_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ)
    (hB : (A + Matrix.scalar ι t).IsHermitian) (k : ι) :
    hB.eigenvalues k = hA.eigenvalues k + t := by
  have hsub : A - Matrix.scalar ι (-t) = A + Matrix.scalar ι t := by
    rw [map_neg, sub_neg_eq_add]
  have hB' : (A - Matrix.scalar ι (-t)).IsHermitian := hsub.symm ▸ hB
  have h := eigenvalues_sub_scalar hA (-t) hB' k
  simpa only [hsub, sub_neg_eq_add] using h


/-- Common shift of the diagonal coordinates of the infinite array. -/
def shiftedArray {Ω : Type*} (W : UpperIndex → Ω → ℝ) (t : ℝ) : UpperIndex → Ω → ℝ :=
  fun u ω => W u ω + if u.val.1 = u.val.2 then t else 0

lemma normalizedMatrix_shiftedArray {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (t : ℝ) (n : ℕ+) (ω : Ω) :
    normalizedMatrix (shiftedArray W t) n ω = normalizedMatrix W n ω +
      Matrix.scalar (Fin (n : ℕ)) (t / Real.sqrt (n : ℝ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    normalizedMatrix, symmetricEntry, shiftedArray]
  by_cases hij : i = j
  · subst j
    simp only [min_self, max_self, ↓reduceIte, add_div]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hmin : min i.val j.val ≠ max i.val j.val := by
      intro h
      have hi : i.val ≤ j.val := by
        calc
          i.val ≤ max i.val j.val := le_max_left _ _
          _ = min i.val j.val := h.symm
          _ ≤ j.val := min_le_right _ _
      have hj : j.val ≤ i.val := by
        calc
          j.val ≤ max i.val j.val := le_max_right _ _
          _ = min i.val j.val := h.symm
          _ ≤ i.val := min_le_left _ _
      exact hval (le_antisymm hi hj)
    simp only [hij, hmin, ↓reduceIte, add_zero]

lemma eigenvalue_shiftedArray {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (t : ℝ) (n : ℕ+) (k : Fin (n : ℕ)) (ω : Ω) :
    eigenvalue (shiftedArray W t) n k ω = eigenvalue W n k ω + t / Real.sqrt (n : ℝ) := by
  have hM := normalizedMatrix_shiftedArray W t n ω
  have hB : (normalizedMatrix W n ω +
      Matrix.scalar (Fin (n : ℕ)) (t / Real.sqrt (n : ℝ))).IsHermitian :=
    hM ▸ normalizedMatrix_isHermitian (shiftedArray W t) n ω
  have h := eigenvalues_add_scalar (normalizedMatrix_isHermitian W n ω)
    (t / Real.sqrt (n : ℝ)) hB k
  simpa only [eigenvalue, hM] using h

end LogEnergyPilot.Theorem11
