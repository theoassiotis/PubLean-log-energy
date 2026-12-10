import LogEnergyPilot.Theorem12.DiagonalPerturbation
import LogEnergyPilot.Theorem12.SpectralAveraging
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Counting the two clusters of three roots, without assuming simple roots.
The root-sum (trace) identity prevents a change of cluster multiplicity. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma triple_cluster_count (v : Fin 3 → ℂ) (a : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hnear : ∀ i, ‖v i‖ ≤ r ∨ ‖v i - a‖ ≤ r)
    (hsum : ‖(∑ i, v i) - a‖ ≤ r) (hsmall : 4 * r < ‖a‖) :
    (Finset.univ.filter (fun i => ‖v i - a‖ ≤ r)).card = 1 ∧
      (Finset.univ.filter (fun i => ‖v i‖ ≤ r)).card = 2 := by
  classical
  let T : Finset (Fin 3) := Finset.univ.filter (fun i => ‖v i - a‖ ≤ r)
  have herror (i : Fin 3) : ‖v i - (if i ∈ T then a else 0)‖ ≤ r := by
    by_cases hi : i ∈ T
    · rw [if_pos hi]
      exact (Finset.mem_filter.mp hi).2
    · rw [if_neg hi, sub_zero]
      exact (hnear i).resolve_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hcenters : (∑ i : Fin 3, if i ∈ T then a else 0) = (T.card : ℂ) * a := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have herr : ‖(∑ i, v i) - (T.card : ℂ) * a‖ ≤ 3 * r := by
    rw [← hcenters, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => herror i)).trans_eq (by norm_num))
  have hcountnorm : ‖((T.card : ℂ) - 1) * a‖ ≤ 4 * r := by
    calc
      _ = ‖((∑ i, v i) - a) - ((∑ i, v i) - (T.card : ℂ) * a)‖ := by congr 1; ring
      _ ≤ ‖(∑ i, v i) - a‖ + ‖(∑ i, v i) - (T.card : ℂ) * a‖ := norm_sub_le _ _
      _ ≤ r + 3 * r := add_le_add hsum herr
      _ = _ := by ring
  have hcard : T.card ≤ 3 := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
  have hT : T.card = 1 := by
    by_contra hne
    have hcases : T.card = 0 ∨ T.card = 2 ∨ T.card = 3 := by omega
    have hk : 1 ≤ ‖(T.card : ℂ) - 1‖ := by
      rcases hcases with h | h | h <;> rw [h] <;> norm_num
    rw [norm_mul] at hcountnorm
    have h := mul_le_mul_of_nonneg_right hk (norm_nonneg a)
    nlinarith only [h, hcountnorm, hsmall]
  refine ⟨hT, ?_⟩
  have hfilter : (Finset.univ.filter (fun i => ‖v i‖ ≤ r)) = Finset.univ.filter (fun i => i ∉ T) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi hTmem
      have hia := (Finset.mem_filter.mp hTmem).2
      have htriangle : ‖a‖ ≤ ‖v i‖ + ‖v i - a‖ := by
        have h := norm_sub_le (v i) (v i - a)
        rw [show v i - (v i - a) = a by ring] at h
        exact h
      nlinarith only [hr, hi, hia, htriangle, hsmall]
    · intro hi
      exact (hnear i).resolve_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [hfilter]
  have htotal := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun i : Fin 3 => i ∈ T)
  have hsame : Finset.univ.filter (fun i : Fin 3 => i ∈ T) = T := by ext i; simp
  rw [hsame, hT] at htotal
  norm_num at htotal
  omega

lemma matrixSpectrum_sum_eq_trace (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, (matrixSpectrum n M).val i) = M.trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, ← matrixSpectrum_roots]
  simp only [Multiset.sum_coe, List.sum_ofFn]

lemma matrixEmpiricalMeasure_closedBall_eq_card (n : ℕ+)
    (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) (c : ℂ) (r : ℝ) :
    matrixEmpiricalMeasure n M (Metric.closedBall c r) = (n : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter (fun i => ‖(matrixSpectrum n M).val i - c‖ ≤ r)).card : ℝ≥0∞) := by
  classical
  rw [matrixEmpiricalMeasure_apply_spectrum n M _ Metric.isClosed_closedBall.measurableSet]
  congr 1
  simp only [Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A quantitative disk count for a perturbation of diag(a,0,0).
All three characteristic roots are counted with algebraic multiplicity. -/
theorem diagonal_three_cluster_masses (N : Matrix (Fin 3) (Fin 3) ℂ) (a : ℂ)
    (r : ℝ) (hr : 0 ≤ r)
    (hbound : 3 * ‖N - Matrix.diagonal ![a, 0, 0]‖ ≤ r) (hsmall : 4 * r < ‖a‖) :
    matrixEmpiricalMeasure 3 N (Metric.closedBall 0 r) = (2 / 3 : ℝ≥0∞) ∧
      matrixEmpiricalMeasure 3 N (Metric.closedBall a r) = (1 / 3 : ℝ≥0∞) := by
  let E := N - Matrix.diagonal ![a, 0, 0]
  have hN : Matrix.diagonal ![a, 0, 0] + E = N := by dsimp [E]; abel
  have hnear (i : Fin 3) : ‖(matrixSpectrum 3 N).val i‖ ≤ r ∨ ‖(matrixSpectrum 3 N).val i - a‖ ≤ r := by
    have hz : N.charpoly.IsRoot ((matrixSpectrum 3 N).val i) :=
      (Polynomial.mem_roots (Matrix.charpoly_monic N).ne_zero).mp
        (by rw [← matrixSpectrum_roots]; exact List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hz' : (Matrix.diagonal ![a, 0, 0] + E).charpoly.IsRoot ((matrixSpectrum 3 N).val i) := by
      rw [hN]
      exact hz
    obtain ⟨j, hj⟩ := charpoly_root_near_diagonal 3 ![a, 0, 0] E _ hz'
    have hjr := hj.trans hbound
    fin_cases j
    · exact Or.inr (by simpa using hjr)
    · exact Or.inl (by simpa using hjr)
    · exact Or.inl (by simpa using hjr)
  have htrace : ‖N.trace - a‖ ≤ r := by
    have heq : N.trace - a = ∑ i : Fin 3, E i i := by
      simp only [E, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    rw [heq]
    calc
      _ ≤ ∑ i : Fin 3, ‖E i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ‖E‖ := Finset.sum_le_sum (fun i _ =>
        (norm_le_pi_norm (E i) i).trans (norm_le_pi_norm E i))
      _ ≤ r := by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hbound
  have hsum : ‖(∑ i, (matrixSpectrum 3 N).val i) - a‖ ≤ r := by
    rw [matrixSpectrum_sum_eq_trace]
    exact htrace
  obtain ⟨ha, hz⟩ := triple_cluster_count (matrixSpectrum 3 N).val a r hr hnear hsum hsmall
  constructor
  · rw [matrixEmpiricalMeasure_closedBall_eq_card]
    simp only [PNat.val_ofNat, sub_zero]
    rw [hz]
    rw [div_eq_mul_inv, mul_comm]
    rfl
  · rw [matrixEmpiricalMeasure_closedBall_eq_card]
    simp only [PNat.val_ofNat]
    rw [ha]
    simp only [Nat.cast_one, mul_one, one_div]
    rfl

end LogEnergyPilot.Theorem12
