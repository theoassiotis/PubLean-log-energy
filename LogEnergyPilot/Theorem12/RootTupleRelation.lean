import LogEnergyPilot.Theorem12.SpectralMomentBounds
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Maps.Basic

/-! Closed root-tuple relations and bounds, including repeated characteristic roots. -/

open MeasureTheory Set Polynomial Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

instance complexMatrixNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → ℂ))

instance complexMatrixProperSpace (n : ℕ) : ProperSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (ProperSpace (Fin n → Fin n → ℂ))

/-- A tuple encodes the full characteristic polynomial, via all natural evaluation points. -/
def rootTupleRelation (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Prop :=
  ∀ m : ℕ, (∏ i, ((m : ℂ) - v i)) = (Matrix.scalar (Fin n) (m : ℂ) - M).det

lemma isClosed_rootTupleRelation (n : ℕ) :
    IsClosed {p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) | rootTupleRelation n p.1 p.2} := by
  unfold rootTupleRelation
  simp only [setOf_forall]
  apply isClosed_iInter
  intro m
  apply isClosed_eq
  · exact continuous_finset_prod _ (fun i _ => continuous_const.sub
      ((continuous_apply i).comp continuous_snd))
  · exact (continuous_const.sub continuous_fst).matrix_det

lemma rootTupleRelation_matrixSpectrum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    rootTupleRelation n M (matrixSpectrum n M).val := by
  intro m
  rw [← Matrix.eval_charpoly, charpoly_eq_prod_matrixSpectrum]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

lemma rootTupleRelation_roots {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (hv : rootTupleRelation n M v) : (List.ofFn v : Multiset ℂ) = M.charpoly.roots := by
  have heq : (∏ i, (X - C (v i))) = M.charpoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite (Set.range (fun m : ℕ => (m : ℂ))) :=
      Set.infinite_range_of_injective Nat.cast_injective
    apply hinf.mono
    rintro _ ⟨m, rfl⟩
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Matrix.eval_charpoly] using hv m
  rw [← complex_roots_prod_ofFn, heq]

lemma rootTupleRelation_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (hv : rootTupleRelation n M v) (φ : ℂ → ℝ) :
    (∑ i, φ (v i)) = ∑ i, φ ((matrixSpectrum n M).val i) := by
  have hroots := (rootTupleRelation_roots hv).trans (matrixSpectrum_roots n M).symm
  have h := congrArg (fun s : Multiset ℂ => (s.map φ).sum) hroots
  simpa only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn, Function.comp_apply] using h

lemma matrixSpectrum_norm_bound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hM : ‖M‖ ≤ R) :
    ‖(matrixSpectrum n M).val‖ ≤ (n : ℝ) ^ 2 * R := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) hR)).mpr
  intro k
  have hmem : (matrixSpectrum n M).val k ∈ M.charpoly.roots := by
    rw [← matrixSpectrum_roots]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have hz := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hmem
  calc
    _ ≤ ∑ ij : Fin n × Fin n, ‖M ij.1 ij.2‖ := charpoly_root_norm_le_sum n M _ hz
    _ ≤ ∑ _ij : Fin n × Fin n, R := Finset.sum_le_sum (fun ij _ =>
      ((norm_le_pi_norm (M ij.1) ij.2).trans (norm_le_pi_norm M ij.1)).trans hM)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, pow_two]

end LogEnergyPilot.Theorem12
