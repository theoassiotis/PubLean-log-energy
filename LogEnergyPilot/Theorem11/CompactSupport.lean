import LogEnergyPilot.Theorem11.Entries
import LogEnergyPilot.Theorem11.Empirical
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! All-dimensional compact support from the bounded matrix entries. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma abs_eigenvalue_le_card_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) (C : ℝ)
    (hbound : ∀ i j, |A i j| ≤ C) :
    |hA.eigenvalues k| ≤ (Fintype.card ι : ℝ) * C := by
  have hspec : hA.eigenvalues k ∈ spectrum ℝ A.toLin' := by
    rw [Matrix.spectrum_toLin']
    exact hA.eigenvalues_mem_spectrum_real k
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball (Module.End.HasEigenvalue.of_mem_spectrum hspec)
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  simp only [Real.norm_eq_abs] at hi
  calc
    |hA.eigenvalues k| ≤ |hA.eigenvalues k - A i i| + |A i i| := by
      simpa only [sub_add_cancel] using abs_add_le (hA.eigenvalues k - A i i) (A i i)
    _ ≤ (∑ j ∈ Finset.univ.erase i, |A i j|) + |A i i| := add_le_add_right hi _
    _ = ∑ j, |A i j| := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ ≤ ∑ _j : ι, C := Finset.sum_le_sum (fun j _ => hbound i j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma ae_eigenvalue_mem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+) :
    ∀ᵐ ω ∂P, ∀ k : Fin (n : ℕ),
      eigenvalue W n k ω ∈ Icc (-(2 * (n : ℝ))) (2 * (n : ℝ)) := by
  have hentry (i j : Fin (n : ℕ)) :
      ∀ᵐ ω ∂P, |symmetricEntry W i.val j.val ω| ≤ 2 := by
    exact (entry_ae_mem P _ (hW _) (hlaw _)).mono fun _ h => abs_le.mpr h
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin (n : ℕ), |symmetricEntry W i.val j.val ω| ≤ 2 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hentry i j
  filter_upwards [hall] with ω hω
  intro k
  apply abs_le.mp
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hmatrix (i j : Fin (n : ℕ)) : |normalizedMatrix W n ω i j| ≤ 2 := by
    rw [normalizedMatrix, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) hsqrt).trans (hω i j)
  have h := abs_eigenvalue_le_card_mul (normalizedMatrix_isHermitian W n ω) k 2 hmatrix
  simpa only [Fintype.card_fin, mul_comm] using h

lemma meanMeasure_compact_support {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+)
    (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    ∃ K : Set ℝ, IsCompact K ∧ ρ Kᶜ = 0 := by
  let K : Set ℝ := Icc (-(2 * (n : ℝ))) (2 * (n : ℝ))
  refine ⟨K, isCompact_Icc, ?_⟩
  rw [hρ Kᶜ measurableSet_Icc.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_eigenvalue_mem P W hW hlaw n] with ω hω
  rw [empiricalMeasure_apply W n ω Kᶜ measurableSet_Icc.compl]
  have hzero : (∑ k : Fin (n : ℕ), Kᶜ.indicator
      (fun _ : ℝ => (1 : ℝ≥0∞)) (eigenvalue W n k ω)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : eigenvalue W n k ω ∉ Kᶜ := by
      intro hk
      exact hk (hω k)
    exact indicator_of_notMem hk _
  rw [hzero, mul_zero]
  rfl

end LogEnergyPilot.Theorem11
