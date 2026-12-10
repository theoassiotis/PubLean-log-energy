import LogEnergyPilot.Theorem12.SpectralTestContinuity
import LogEnergyPilot.Theorem12.SpectralAveraging
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Bounded continuous spectral tests and integration against expected spectral laws. -/

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The normalized sum over all characteristic roots. -/
def matrixSpectralTest (n : ℕ+) (φ : ℂ → ℝ) (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) : ℝ :=
  (n : ℝ)⁻¹ * spectralTestSum n φ M

lemma continuous_matrixSpectralTest (n : ℕ+) (φ : ℂ → ℝ) (hφ : Continuous φ) :
    Continuous (matrixSpectralTest n φ) :=
  continuous_const.mul (continuous_spectralTestSum n φ hφ)

lemma norm_matrixSpectralTest_le (n : ℕ+) (φ : ℂ →ᵇ ℝ)
    (M : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ) : ‖matrixSpectralTest n φ M‖ ≤ ‖φ‖ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  unfold matrixSpectralTest spectralTestSum
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hn]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ‖φ ((matrixSpectrum n M).val i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin (n : ℕ), ‖φ‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => φ.norm_coe_le_norm _)) (inv_nonneg.mpr hn.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

lemma integrable_matrixSpectralTest (n : ℕ+) (φ : ℂ →ᵇ ℝ)
    (Q : Measure (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ)) [IsFiniteMeasure Q] :
    Integrable (matrixSpectralTest n φ) Q := by
  apply (integrable_const ‖φ‖).mono' (continuous_matrixSpectralTest n φ φ.continuous).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_matrixSpectralTest_le n φ)

lemma matrixSpectralLaw_integral (n : ℕ+)
    (Q : Measure (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ)) [IsFiniteMeasure Q] (φ : ℂ →ᵇ ℝ) :
    (∫ z, φ z ∂matrixSpectralLaw n Q) = ∫ M, matrixSpectralTest n φ M ∂Q := by
  have hcoord (k : Fin (n : ℕ)) := measurable_matrixSpectrum_coordinate n (fun M => M) measurable_id k
  have hi (k : Fin (n : ℕ)) : Integrable (fun M => φ ((matrixSpectrum n M).val k)) Q :=
    (BoundedContinuousFunction.integrable (Measure.map (fun M => (matrixSpectrum n M).val k) Q) φ).comp_measurable (hcoord k)
  rw [matrixSpectralLaw, integral_smul_measure,
    integral_finset_sum_measure (fun k _ => BoundedContinuousFunction.integrable _ φ)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [integral_map (hcoord _).aemeasurable φ.continuous.aestronglyMeasurable]
  unfold matrixSpectralTest spectralTestSum
  rw [integral_const_mul, integral_finset_sum _ (fun k _ => hi k)]

end LogEnergyPilot.Theorem12
