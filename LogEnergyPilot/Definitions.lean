import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp


/-! extended logarithmic kernel and its two nonnegative integrals. -/

open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot


def logKernel (p : ℝ × ℝ) : EReal :=
  -ENNReal.log (ENNReal.ofReal |p.1 - p.2|)

def positiveEnergy (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ p, (logKernel p).toENNReal ∂(μ.prod μ)

def negativeEnergy (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ p, (-logKernel p).toENNReal ∂(μ.prod μ)

end LogEnergyPilot
