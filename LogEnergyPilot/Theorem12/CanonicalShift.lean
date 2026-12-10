import LogEnergyPilot.Theorem12.GinibreProduct
import LogEnergyPilot.Theorem12.SpectrumMeasurable

/-! The normalized canonical matrix is a residual matrix plus the independent source scalar shift. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The normalized source matrix on the canonical Bernoulli/Ginibre product. -/
def canonicalNormalizedMatrix (n : ℕ+) (ε : NoiseScale)
    (p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ)) :
    Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ :=
  fun i j => separatedEntries ε p (i, j) / (Real.sqrt (n : ℝ) : ℂ)

/-- The same matrix with only the scalar Ginibre component removed. -/
def canonicalResidualMatrix (n : ℕ+) (ε : NoiseScale)
    (p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ)) :
    Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ :=
  fun i j => ((p.1 (i, j) : ℂ) + (ε.val : ℂ) * ginibreResidual n p.2 (i, j)) /
    ((Real.sqrt (1 + ε.val ^ 2) : ℂ) * (Real.sqrt (n : ℝ) : ℂ))

/-- The scale ε/(n√(1+ε²)) in Section 4. -/
def spectralNoiseScale (n : ℕ+) (ε : NoiseScale) : ℝ :=
  ε.val / ((n : ℝ) * Real.sqrt (1 + ε.val ^ 2))

lemma spectralNoiseScale_pos (n : ℕ+) (ε : NoiseScale) : 0 < spectralNoiseScale n ε := by
  unfold spectralNoiseScale
  exact div_pos ε.property (mul_pos (by exact_mod_cast n.pos) (Real.sqrt_pos.mpr (by positivity)))

lemma spectralNoiseScale_density_bound (n : ℕ+) (ε : NoiseScale) :
    1 / (Real.pi * spectralNoiseScale n ε ^ 2) =
      (n : ℝ) ^ 2 * (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2) := by
  have hε : ε.val ≠ 0 := ε.property.ne'
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.pos.ne'
  have hs : Real.sqrt (1 + ε.val ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold spectralNoiseScale
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma measurable_canonicalNormalizedMatrix (n : ℕ+) (ε : NoiseScale) :
    Measurable (canonicalNormalizedMatrix n ε) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply (i, j)).comp (measurable_separatedEntries ε)).div_const _

lemma measurable_canonicalResidualMatrix (n : ℕ+) (ε : NoiseScale) :
    Measurable (canonicalResidualMatrix n ε) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact ((Complex.measurable_ofReal.comp ((measurable_pi_apply (i, j)).comp measurable_fst)).add
    (measurable_const.mul (((measurable_pi_apply (i, j)).comp (measurable_ginibreResidual n)).comp measurable_snd))).div_const _

lemma canonicalNormalizedMatrix_eq_shift (n : ℕ+) (ε : NoiseScale)
    (p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ)) :
    canonicalNormalizedMatrix n ε p = canonicalResidualMatrix n ε p +
      Matrix.scalar (Fin (n : ℕ)) ((spectralNoiseScale n ε : ℂ) * ginibreScalar n p.2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  have ht : (Real.sqrt (1 + ε.val ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = ((n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn.le]
  ext i j
  simp only [canonicalNormalizedMatrix, canonicalResidualMatrix, separatedEntries, pairedEntry,
    ginibreResidual, scalarMatrixDirection, PiLp.toLp_apply, Matrix.add_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, spectralNoiseScale, Complex.ofReal_div, Complex.ofReal_mul]
  by_cases h : i = j
  · simp only [h, ite_true, Complex.ofReal_div, Complex.ofReal_one]
    field_simp
    rw [← hs2]
    ring
  · simp only [if_neg h, Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
    field_simp

/-- Law transfer at the actual matrix normalization; no spectral estimate is a premise. -/
theorem normalizedMatrix_law_canonical {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hiA : iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) => fun ω => A n ε ω ij.1 ij.2) P)
    (hlA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P) :
    Measure.map (normalizedMatrix A n ε) P = Measure.map (canonicalNormalizedMatrix n ε)
      ((Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure)).prod
        (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure))) := by
  let F : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) → Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ :=
    fun v i j => v (i, j) / (Real.sqrt (n : ℝ) : ℂ)
  have hF : Measurable F := by fun_prop
  have hflat : Measurable (fun ω => fun ij : Fin (n : ℕ) × Fin (n : ℕ) => A n ε ω ij.1 ij.2) :=
    measurable_pi_lambda _ hA
  calc
    _ = Measure.map F (Measure.map (fun ω => fun ij : Fin (n : ℕ) × Fin (n : ℕ) => A n ε ω ij.1 ij.2) P) := by
      rw [Measure.map_map hF hflat]
      rfl
    _ = _ := by
      rw [matrix_law_canonical_arrays P X G A hX hG hind hlX hlG n ε hA hiA hlA,
        Measure.map_map hF (measurable_separatedEntries ε)]
      rfl

end LogEnergyPilot.Theorem12
