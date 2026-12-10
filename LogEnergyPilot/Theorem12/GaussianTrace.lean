import LogEnergyPilot.Theorem12.GaussianProjection

/-! The normalized trace of the canonical Ginibre array is circular Gaussian. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The unit vector in the real scalar-matrix direction. -/
def scalarMatrixDirection (n : ℕ+) : EuclideanSpace ℝ (Fin (n : ℕ) × Fin (n : ℕ)) :=
  WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then 1 / Real.sqrt (n : ℝ) else 0)

lemma scalarMatrixDirection_norm_sq (n : ℕ+) : ‖scalarMatrixDirection n‖ ^ 2 = 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hpoint (ij : Fin (n : ℕ) × Fin (n : ℕ)) :
      ‖scalarMatrixDirection n ij‖ ^ 2 = if ij.1 = ij.2 then 1 / (n : ℝ) else 0 := by
    by_cases h : ij.1 = ij.2
    · simp only [scalarMatrixDirection, PiLp.toLp_apply, if_pos h, Real.norm_eq_abs,
        sq_abs, div_pow, one_pow, Real.sq_sqrt hn.le]
    · simp only [scalarMatrixDirection, PiLp.toLp_apply, if_neg h, norm_zero]
      norm_num
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hpoint]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hn.ne'

lemma scalarMatrixDirection_norm (n : ℕ+) : ‖scalarMatrixDirection n‖ = 1 := by
  nlinarith only [scalarMatrixDirection_norm_sq n, norm_nonneg (scalarMatrixDirection n)]

lemma scalarMatrixDirection_projection (n : ℕ+)
    (g : (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) :
    (∑ ij, ((scalarMatrixDirection n ij : ℝ) : ℂ) * g ij) =
      (∑ i : Fin (n : ℕ), g (i, i)) / (Real.sqrt (n : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [scalarMatrixDirection, PiLp.toLp_apply, apply_ite Complex.ofReal, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  ring

/-- The Gaussian marginal for gₙ in Section 4; residual independence is proved in GinibreDecomposition. -/
theorem normalized_Ginibre_trace_law (n : ℕ+) :
    Measure.map (fun g : (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ =>
      (∑ i : Fin (n : ℕ), g (i, i)) / (Real.sqrt (n : ℝ) : ℂ))
      (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure)) = gaussianMeasure := by
  have h := complexGaussian_unit_projection_law (⟨0, n.pos⟩, ⟨0, n.pos⟩)
    (scalarMatrixDirection n) (scalarMatrixDirection_norm n)
  simpa only [scalarMatrixDirection_projection] using h

end LogEnergyPilot.Theorem12
