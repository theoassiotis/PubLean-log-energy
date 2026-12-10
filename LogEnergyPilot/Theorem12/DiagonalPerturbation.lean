import LogEnergyPilot.Theorem12.RootTupleRelation

/-! Elementary diagonal perturbation bounds for the dimension-three cluster argument.
The matrix norm is the coordinate maximum norm already used for root-tuple compactness. -/

open MeasureTheory Set Polynomial
noncomputable section
namespace LogEnergyPilot.Theorem12

instance complexMatrixNormSMulClass (n : ℕ) : NormSMulClass ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (NormSMulClass ℂ (Fin n → Fin n → ℂ))

lemma matrix_mul_norm_le (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖A * B‖ ≤ (n : ℝ) * ‖A‖ * ‖B‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  calc
    ‖(A * B) i j‖ ≤ ∑ k, ‖A i k * B k j‖ := by rw [Matrix.mul_apply]; exact norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i))
        ((norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma charpoly_root_near_diagonal (n : ℕ) (d : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : (Matrix.diagonal d + E).charpoly.IsRoot z) :
    ∃ i : Fin n, ‖z - d i‖ ≤ (n : ℝ) * ‖E‖ := by
  have heig : Module.End.HasEigenvalue (Matrix.diagonal d + E).toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hz
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  refine ⟨i, ?_⟩
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖(Matrix.diagonal d + E) i j‖) =
      ∑ j ∈ Finset.univ.erase i, ‖E i j‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne d (Finset.mem_erase.mp hj).1.symm, zero_add]
  rw [hoff, Matrix.add_apply, Matrix.diagonal_apply_eq] at hi
  calc
    ‖z - d i‖ = ‖(z - (d i + E i i)) + E i i‖ := by congr 1; ring
    _ ≤ ‖z - (d i + E i i)‖ + ‖E i i‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖E i j‖) + ‖E i i‖ := add_le_add_right hi _
    _ = ∑ j, ‖E i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ ≤ ∑ _j : Fin n, ‖E‖ := Finset.sum_le_sum (fun j _ =>
      (norm_le_pi_norm (E i) j).trans (norm_le_pi_norm E i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

def clusterBasis : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 1; 1, -1, 0; 1, 0, -1]
def clusterBasisInv : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 / 3, 1 / 3, 1 / 3; 1 / 3, -2 / 3, 1 / 3; 1 / 3, 1 / 3, -2 / 3]

lemma clusterBasis_mul_inv : clusterBasis * clusterBasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [clusterBasis, clusterBasisInv, Matrix.mul_apply, Fin.sum_univ_succ]

lemma clusterBasis_inv_mul : clusterBasisInv * clusterBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [clusterBasis, clusterBasisInv, Matrix.mul_apply, Fin.sum_univ_succ]

def commonTriple (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun _ _ => a / 3

lemma clusterBasis_diagonalizes (a : ℂ) :
    clusterBasisInv * (commonTriple a) * clusterBasis = Matrix.diagonal ![a, 0, 0] := by
  have hbase : clusterBasisInv * commonTriple (1 : ℂ) * clusterBasis =
      Matrix.diagonal ![1, 0, 0] := by
    have hmid : clusterBasisInv * commonTriple (1 : ℂ) =
        !![1 / 3, 1 / 3, 1 / 3; 0, 0, 0; 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [commonTriple, clusterBasisInv, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hmid]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [clusterBasis, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal,
        Matrix.vecMul, dotProduct]
  have hscale : commonTriple a = a • commonTriple (1 : ℂ) := by
    ext i j
    simp only [commonTriple, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hscale, mul_smul_comm, smul_mul_assoc, hbase]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    fin_cases i <;> simp
  · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero]

lemma clusterBasis_charpoly (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (clusterBasisInv * M * clusterBasis).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, clusterBasis_mul_inv, one_mul]

end LogEnergyPilot.Theorem12
