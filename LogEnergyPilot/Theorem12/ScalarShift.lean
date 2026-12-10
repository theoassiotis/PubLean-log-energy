import LogEnergyPilot.Theorem12.SpectrumMeasurable

/-! Scalar translation of the entire spectral measure, retaining all multiplicities. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma charpoly_add_scalar (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    (M + Matrix.scalar (Fin n) a).charpoly = M.charpoly.comp (X - C a) := by
  have h := Matrix.charpoly_sub_scalar M (-a)
  simpa only [map_neg, sub_neg_eq_add, Polynomial.C_neg, ← sub_eq_add_neg] using h

lemma charpoly_roots_add_scalar (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    (M + Matrix.scalar (Fin n) a).charpoly.roots = M.charpoly.roots.map (fun z => z + a) := by
  have hp : (M + Matrix.scalar (Fin n) a).charpoly =
      ∏ i, (X - C ((matrixSpectrum n M).val i + a)) := by
    rw [charpoly_add_scalar, charpoly_eq_prod_matrixSpectrum, Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_add]
    ring
  rw [hp, complex_roots_prod_ofFn, ← matrixSpectrum_roots]
  simp only [Multiset.map_coe, List.map_ofFn]
  rfl

lemma map_sum_dirac_multiset (f : ℂ → ℂ) (hf : Measurable f) (s : Multiset ℂ) :
    Measure.map f ((s.map (fun z => Measure.dirac z)).sum) =
      ((s.map f).map (fun z => Measure.dirac z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero, Measure.map_zero]
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Measure.map_add _ _ hf,
      Measure.map_dirac hf, ih]

/-- The empirical measure of a matrix already expressed in spectral units. -/
def matrixEmpiricalMeasure (n : ℕ+) (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) : Measure ℂ :=
  (n : ℝ≥0∞)⁻¹ • (M.charpoly.roots.map (fun z => Measure.dirac z)).sum

lemma empiricalMeasure_eq_matrixEmpiricalMeasure {Ω : Type*} (A : MatrixFamily Ω)
    (n : ℕ+) (ε : NoiseScale) (ω : Ω) :
    empiricalMeasure A n ε ω = matrixEmpiricalMeasure n (normalizedMatrix A n ε ω) := rfl

lemma matrixEmpiricalMeasure_add_scalar (n : ℕ+)
    (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) (a : ℂ) :
    matrixEmpiricalMeasure n (M + Matrix.scalar (Fin (n : ℕ)) a) =
      Measure.map (fun z => z + a) (matrixEmpiricalMeasure n M) := by
  rw [matrixEmpiricalMeasure, matrixEmpiricalMeasure, Measure.map_smul,
    map_sum_dirac_multiset _ (show Measurable (fun z : ℂ => z + a) from measurable_id.add_const a), charpoly_roots_add_scalar]

end LogEnergyPilot.Theorem12
