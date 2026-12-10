import LogEnergyPilot.Definitions
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.PNat.Basic

/-! Literal definitions for Theorem 1.1. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
namespace LogEnergyPilot.Theorem11

/-- The standard variance-one semicircle density, zero outside [-2,2]. -/
def semicircleDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi))

def semicircleMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity semicircleDensity

/-- Upper-triangular entries of a single infinite array, indexed from zero. -/
abbrev UpperIndex := {ij : ℕ × ℕ // ij.1 ≤ ij.2}

/-- Reflection of the upper triangular array; no independently sampled lower entries. -/
def symmetricEntry {Ω : Type*} (W : UpperIndex → Ω → ℝ) (i j : ℕ) (ω : Ω) : ℝ :=
  W ⟨(min i j, max i j), min_le_max (a := i) (b := j)⟩ ω

def normalizedMatrix {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (ω : Ω) : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ :=
  fun i j => symmetricEntry W i.val j.val ω / Real.sqrt (n : ℝ)

lemma normalizedMatrix_isHermitian {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (ω : Ω) : (normalizedMatrix W n ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, normalizedMatrix, symmetricEntry,
    min_comm j.val i.val, max_comm j.val i.val]

/-- All n real eigenvalues with algebraic multiplicity, using Mathlib's spectral theorem. -/
def eigenvalue {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (k : Fin (n : ℕ)) (ω : Ω) : ℝ :=
  (normalizedMatrix_isHermitian W n ω).eigenvalues k

/-- The empirical spectral measure of the normalized matrix at one sample. -/
def empiricalMeasure {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (ω : Ω) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ k : Fin (n : ℕ), Measure.dirac (eigenvalue W n k ω)

def p0 : ℝ := semicircleMeasure.real (Ioo (3 / 2 : ℝ) 2)

end LogEnergyPilot.Theorem11
