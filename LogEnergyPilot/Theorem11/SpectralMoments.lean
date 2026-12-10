import LogEnergyPilot.Theorem11.CompactSupport

/-! Spectral trace identities and the second moment of the normalized matrix. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma trace_sq_eq_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ k, (hA.eigenvalues k) ^ 2 := by
  let U := hA.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal hA.eigenvalues
  have hAeq : A = (U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hpow : A * A = (U : Matrix ι ι ℝ) * (D * D) * star (U : Matrix ι ι ℝ) := by
    calc
      _ = (U : Matrix ι ι ℝ) * (D * (star (U : Matrix ι ι ℝ) * U) * D) *
          star (U : Matrix ι ι ℝ) := by rw [hAeq]; noncomm_ring
      _ = _ := by rw [unitary.coe_star_mul_self, mul_one]
  rw [hpow, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    unitary.coe_star_mul_self, one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]

lemma trace_sq_eq_sum_entries_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, ∑ j, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hs : A j i = A i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA i) j
  rw [hs, pow_two]

lemma integral_normalized_entry_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure)
    (n : ℕ+) (i j : Fin (n : ℕ)) :
    (∫ ω, (normalizedMatrix W n ω i j) ^ 2 ∂P) = (n : ℝ)⁻¹ := by
  have hsq (ω : Ω) : (normalizedMatrix W n ω i j) ^ 2 =
      (symmetricEntry W i.val j.val ω) ^ 2 / (n : ℝ) := by
    rw [normalizedMatrix, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  simp_rw [hsq]
  rw [integral_div]
  have h : (∫ ω, (symmetricEntry W i.val j.val ω) ^ 2 ∂P) = 1 :=
    (entry_moments P _ (hW _) (hlaw _)).2.2.2
  rw [h, one_div]

lemma integrable_normalized_entry_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure)
    (n : ℕ+) (i j : Fin (n : ℕ)) :
    Integrable (fun ω => (normalizedMatrix W n ω i j) ^ 2) P := by
  have hentry : Integrable (fun ω => (symmetricEntry W i.val j.val ω) ^ 2) P :=
    (entry_moments P _ (hW _) (hlaw _)).2.2.1
  have h := hentry.div_const (n : ℝ)
  simpa only [normalizedMatrix, div_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))] using h

lemma integral_normalized_trace_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+) :
    (∫ ω, (normalizedMatrix W n ω * normalizedMatrix W n ω).trace ∂P) = (n : ℝ) := by
  simp_rw [trace_sq_eq_sum_entries_sq (normalizedMatrix_isHermitian W n _)]
  rw [integral_finset_sum]
  · simp_rw [integral_finset_sum _ (fun j _ => integrable_normalized_entry_sq P W hW hlaw n _ j)]
    simp_rw [integral_normalized_entry_sq P W hW hlaw n]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i _
    exact integrable_finset_sum _ (fun j _ => integrable_normalized_entry_sq P W hW hlaw n i j)

end LogEnergyPilot.Theorem11
