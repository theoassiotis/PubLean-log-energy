import LogEnergyPilot.Theorem11.SpectralShift
import LogEnergyPilot.Theorem11.TranslationDensity

/-! Finite upper-triangular coordinates and the observable used in the density proof. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

abbrev FiniteUpper (n : ℕ+) := {ij : Fin (n : ℕ) × Fin (n : ℕ) // ij.1 ≤ ij.2}

def upperEmbedding (n : ℕ+) (u : FiniteUpper n) : UpperIndex :=
  ⟨(u.val.1.val, u.val.2.val), u.property⟩

lemma upperEmbedding_injective (n : ℕ+) : Function.Injective (upperEmbedding n) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (congrArg (fun z : UpperIndex => z.val.1) h)
  · exact Fin.ext (congrArg (fun z : UpperIndex => z.val.2) h)

def arrayCoordinates {Ω : Type*} (W : UpperIndex → Ω → ℝ) (n : ℕ+) (ω : Ω) :
    FiniteUpper n → ℝ := fun u => W (upperEmbedding n u) ω

def finiteMatrix (n : ℕ+) (x : FiniteUpper n → ℝ) :
    Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ :=
  fun i j => x ⟨(min i j, max i j), min_le_max⟩ / Real.sqrt (n : ℝ)

lemma finiteMatrix_isHermitian (n : ℕ+) (x : FiniteUpper n → ℝ) :
    (finiteMatrix n x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, finiteMatrix, min_comm j i, max_comm j i]

def finiteEigenvalue (n : ℕ+) (k : Fin (n : ℕ)) (x : FiniteUpper n → ℝ) : ℝ :=
  (finiteMatrix_isHermitian n x).eigenvalues k

lemma measurable_finiteEigenvalue (n : ℕ+) (k : Fin (n : ℕ)) : Measurable (finiteEigenvalue n k) := by
  apply measurable_matrix_eigenvalue (n : ℕ) (finiteMatrix n) _ (finiteMatrix_isHermitian n) k
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply _).div_const _

lemma measurable_arrayCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) (n : ℕ+) :
    Measurable (arrayCoordinates W n) := by
  apply measurable_pi_lambda
  intro u
  exact hW _

lemma finiteMatrix_arrayCoordinates {Ω : Type*} (W : UpperIndex → Ω → ℝ) (n : ℕ+) (ω : Ω) :
    finiteMatrix n (arrayCoordinates W n ω) = normalizedMatrix W n ω := by
  ext i j
  rfl

lemma finiteEigenvalue_arrayCoordinates {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (k : Fin (n : ℕ)) (ω : Ω) :
    finiteEigenvalue n k (arrayCoordinates W n ω) = eigenvalue W n k ω := by
  unfold finiteEigenvalue eigenvalue
  simp only [finiteMatrix_arrayCoordinates]

lemma arrayCoordinates_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+) :
    Measure.map (arrayCoordinates W n) P = Measure.pi (fun _ : FiniteUpper n => semicircleMeasure) := by
  have hind := hIndep.precomp (upperEmbedding_injective n)
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun u => (hW (upperEmbedding n u)).aemeasurable)).mp hind
  simpa only [hlaw, arrayCoordinates] using h

def diagonalDirection (n : ℕ+) : FiniteUpper n → ℝ := fun u => if u.val.1 = u.val.2 then 1 else 0

lemma finiteMatrix_shift (n : ℕ+) (x : FiniteUpper n → ℝ) (t : ℝ) :
    finiteMatrix n (x + t • diagonalDirection n) = finiteMatrix n x +
      Matrix.scalar (Fin (n : ℕ)) (t / Real.sqrt (n : ℝ)) := by
  ext i j
  simp only [finiteMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagonalDirection,
    Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [min_self, max_self, ↓reduceIte, mul_one, add_div]
  · have hmin : min i j ≠ max i j := by
      intro h
      exact hij (le_antisymm
        ((le_max_left i j).trans (h.symm ▸ min_le_right i j))
        ((le_max_right i j).trans (h.symm ▸ min_le_left i j)))
    simp only [hij, hmin, ↓reduceIte, mul_zero, add_zero]

lemma finiteEigenvalue_shift (n : ℕ+) (k : Fin (n : ℕ)) (x : FiniteUpper n → ℝ) (t : ℝ) :
    finiteEigenvalue n k (x + t • diagonalDirection n) =
      finiteEigenvalue n k x + (Real.sqrt (n : ℝ))⁻¹ * t := by
  have hM := finiteMatrix_shift n x t
  have hB : (finiteMatrix n x + Matrix.scalar (Fin (n : ℕ)) (t / Real.sqrt (n : ℝ))).IsHermitian :=
    hM ▸ finiteMatrix_isHermitian n (x + t • diagonalDirection n)
  have h := eigenvalues_add_scalar (finiteMatrix_isHermitian n x) (t / Real.sqrt (n : ℝ)) hB k
  simpa only [finiteEigenvalue, hM, div_eq_mul_inv, mul_comm t] using h

end LogEnergyPilot.Theorem11
