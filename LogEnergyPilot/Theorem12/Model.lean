import LogEnergyPilot.Definitions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.PNat.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
namespace LogEnergyPilot.Theorem12

/-- The source noise parameter is strictly positive. -/
abbrev NoiseScale := {ε : ℝ // 0 < ε}

def rareMass : ℝ := 1 / 256

def commonMass : ℝ := 255 / 256

/-- The real two-atom law in equation (4). -/
def bernoulliMeasure : Measure ℝ :=
  ENNReal.ofReal commonMass • Measure.dirac (-1 / Real.sqrt 255) +
    ENNReal.ofReal rareMass • Measure.dirac (Real.sqrt 255)

/-- Standard circular complex Gaussian: each real coordinate has variance 1/2. -/
def gaussianDensity (z : ℂ) : ℝ := Real.exp (-‖z‖ ^ 2) / Real.pi

def gaussianMeasure : Measure ℂ :=
  (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (gaussianDensity z))

/-- The entry random variable of Theorem 1.2. -/
def regularizedEntry {Ω : Type*} (X : Ω → ℝ) (G : Ω → ℂ) (ε : NoiseScale) (ω : Ω) : ℂ :=
  ((X ω : ℂ) + (ε.val : ℂ) * G ω) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)

/-- The literal Gaussian-mixture density in Section 4.1. -/
def entryDensity (ε : NoiseScale) (z : ℂ) : ℝ :=
  (1 + ε.val ^ 2) / (Real.pi * ε.val ^ 2) *
    (commonMass * Real.exp (-‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z +
        (1 / Real.sqrt 255 : ℝ)‖ ^ 2 / ε.val ^ 2) +
     rareMass * Real.exp (-‖(Real.sqrt (1 + ε.val ^ 2) : ℂ) * z -
        (Real.sqrt 255 : ℂ)‖ ^ 2 / ε.val ^ 2))

/-- A family of the source matrices; no relation across n or ε is assumed. -/
abbrev MatrixFamily (Ω : Type*) :=
  (n : ℕ+) → NoiseScale → Ω → Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ

def normalizedMatrix {Ω : Type*} (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale) (ω : Ω) :
    Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ :=
  fun i j => A n ε ω i j / (Real.sqrt (n : ℝ) : ℂ)

/-- Every complex eigenvalue with its algebraic multiplicity; no ordering or filler value. -/
def empiricalMeasure {Ω : Type*} (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale) (ω : Ω) :
    Measure ℂ :=
  (n : ℝ≥0∞)⁻¹ •
    (((normalizedMatrix A n ε ω).charpoly.roots).map (fun z => Measure.dirac z)).sum

/-- Extended-real logarithmic kernel, retaining +∞ on the diagonal. -/
def logKernel (p : ℂ × ℂ) : EReal :=
  -ENNReal.log (ENNReal.ofReal ‖p.1 - p.2‖)

def positiveEnergy (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ p, (logKernel p).toENNReal ∂(μ.prod μ)

def negativeEnergy (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ p, (-logKernel p).toENNReal ∂(μ.prod μ)

end LogEnergyPilot.Theorem12
