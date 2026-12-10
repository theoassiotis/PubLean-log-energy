import LogEnergyPilot.Theorem12.GaussianLaw
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal invariance of finite arrays of variance-one-half real Gaussians. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The Euclidean realization of independent real coordinates of a circular Gaussian array. -/
def realGaussianArray (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2)))

instance realGaussianArray_isProbabilityMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (realGaussianArray ι) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable

lemma charFun_gaussian_half (x : ℝ) :
    charFun (gaussianReal 0 (1 / 2)) x = Complex.exp (-(x : ℂ) ^ 2 / 4) := by
  rw [charFun_gaussianReal]
  norm_num only [Complex.ofReal_zero, zero_mul, zero_sub, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 1
  ring

lemma charFun_realGaussianArray (ι : Type*) [Fintype ι] (t : EuclideanSpace ℝ ι) :
    charFun (realGaussianArray ι) t = Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ) / 4) := by
  rw [realGaussianArray, charFun_pi]
  simp only [charFun_gaussian_half]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]

lemma charFun_map_realGaussianArray {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ ι) :
    charFun (Measure.map L (realGaussianArray ι)) t =
      charFun (realGaussianArray ι) (L.symm t) := by
  rw [charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop), charFun_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [L.inner_map_eq_flip]

lemma realGaussianArray_orthogonal_invariant {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    Measure.map L (realGaussianArray ι) = realGaussianArray ι := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_realGaussianArray, charFun_realGaussianArray, charFun_realGaussianArray,
    L.symm.norm_map]

/-- The corresponding coordinate map on ordinary finite tuples. -/
def orthogonalCoordinates {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : ι → ℝ) : ι → ℝ :=
  WithLp.ofLp (L (WithLp.toLp 2 x))

lemma measurable_orthogonalCoordinates {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) : Measurable (orthogonalCoordinates L) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable.comp
    (L.continuous.measurable.comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable)

lemma realGaussian_coordinates_orthogonal_law {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    Measure.map (orthogonalCoordinates L) (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))) =
      Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2)) := by
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
    (measurable_orthogonalCoordinates L)]
  change Measure.map (L ∘ WithLp.toLp 2) _ = realGaussianArray ι
  rw [← Measure.map_map L.continuous.measurable
    (show Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) from
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable)]
  exact realGaussianArray_orthogonal_invariant L

lemma realGaussian_orthogonal_coordinate_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι) :
    Measure.map (fun x => orthogonalCoordinates L x i)
      (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))) = gaussianReal 0 (1 / 2) := by
  rw [show (fun x => orthogonalCoordinates L x i) =
    (Function.eval i) ∘ orthogonalCoordinates L from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_orthogonalCoordinates L),
    realGaussian_coordinates_orthogonal_law]
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 (1 / 2)) i).map_eq

lemma realGaussian_orthogonal_coordinates_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    iIndepFun (fun i x => orthogonalCoordinates L x i)
      (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))) := by
  have hm (i : ι) : AEMeasurable (fun x => orthogonalCoordinates L x i)
      (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))) :=
    ((measurable_pi_apply i).comp (measurable_orthogonalCoordinates L)).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  rw [realGaussian_coordinates_orthogonal_law]
  simp only [realGaussian_orthogonal_coordinate_law]

end LogEnergyPilot.Theorem12
