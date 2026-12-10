import LogEnergyPilot.Theorem12.GaussianTrace
import LogEnergyPilot.Theorem12.OrthogonalResidual

/-! The source scalar/trace-free Ginibre decomposition, including independence. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- gₙ = Tr(G)/√n. -/
def ginibreScalar (n : ℕ+) (g : (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) : ℂ :=
  (∑ i : Fin (n : ℕ), g (i, i)) / (Real.sqrt (n : ℝ) : ℂ)

/-- Rₙ = G - (gₙ/√n) I, in entry coordinates. -/
def ginibreResidual (n : ℕ+) (g : (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) :
    (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ :=
  fun ij => g ij - (scalarMatrixDirection n ij : ℂ) * ginibreScalar n g

lemma measurable_ginibreScalar (n : ℕ+) : Measurable (ginibreScalar n) := by
  unfold ginibreScalar
  exact (Finset.measurable_sum _ (fun i _ => measurable_pi_apply (i, i))).div_const _

lemma measurable_ginibreResidual (n : ℕ+) : Measurable (ginibreResidual n) := by
  apply measurable_pi_lambda
  intro ij
  exact (measurable_pi_apply ij).sub (measurable_const.mul (measurable_ginibreScalar n))

lemma ginibreScalar_law (n : ℕ+) :
    Measure.map (ginibreScalar n)
      (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure)) = gaussianMeasure :=
  normalized_Ginibre_trace_law n

lemma ginibreScalar_indep_residual (n : ℕ+) :
    IndepFun (ginibreScalar n) (ginibreResidual n)
      (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure)) := by
  have h := complexGaussian_projection_indep_residual (⟨0, n.pos⟩, ⟨0, n.pos⟩)
    (scalarMatrixDirection n) (scalarMatrixDirection_norm n)
  simpa only [scalarMatrixDirection_projection, ginibreScalar, ginibreResidual] using h

lemma ginibre_decomposition (n : ℕ+)
    (g : (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) (ij : Fin (n : ℕ) × Fin (n : ℕ)) :
    g ij = (if ij.1 = ij.2 then ginibreScalar n g / (Real.sqrt (n : ℝ) : ℂ) else 0) +
      ginibreResidual n g ij := by
  unfold ginibreResidual scalarMatrixDirection
  rw [PiLp.toLp_apply]
  by_cases h : ij.1 = ij.2
  · simp only [if_pos h, Complex.ofReal_div, Complex.ofReal_one]
    ring
  · simp only [if_neg h, Complex.ofReal_zero, zero_mul, sub_zero, zero_add]

lemma ginibreResidual_trace_zero (n : ℕ+)
    (g : (Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) :
    (∑ i : Fin (n : ℕ), ginibreResidual n g (i, i)) = 0 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hsc : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hs2 : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn.le]
    rfl
  simp only [ginibreResidual, scalarMatrixDirection, PiLp.toLp_apply, ite_true,
    Complex.ofReal_div, Complex.ofReal_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ginibreScalar]
  field_simp
  rw [hs2]
  ring

end LogEnergyPilot.Theorem12
