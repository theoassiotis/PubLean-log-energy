import LogEnergyPilot.Theorem12.ComplexGaussianOrthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Circular Gaussian laws for normalized real directions in a Ginibre array. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma complexOrthogonalCoordinates_re {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : ι → ℂ) (i : ι) :
    (complexOrthogonalCoordinates L x i).re = L (WithLp.toLp 2 (fun j => (x j).re)) i := rfl

lemma complexOrthogonalCoordinates_im {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : ι → ℂ) (i : ι) :
    (complexOrthogonalCoordinates L x i).im = L (WithLp.toLp 2 (fun j => (x j).im)) i := rfl

lemma orthogonal_coordinate_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι)
    (u : EuclideanSpace ℝ ι) (hu : L.symm (EuclideanSpace.single i 1) = u)
    (x : EuclideanSpace ℝ ι) : L x i = ∑ j, u j * x j := by
  have h := L.symm.inner_map_eq_flip (EuclideanSpace.single i 1) x
  rw [hu, EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  simpa only [mul_comm] using h.symm

lemma complex_orthogonal_coordinate_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι)
    (u : EuclideanSpace ℝ ι) (hu : L.symm (EuclideanSpace.single i 1) = u) (x : ι → ℂ) :
    complexOrthogonalCoordinates L x i = ∑ j, (u j : ℂ) * x j := by
  apply Complex.ext
  · rw [complexOrthogonalCoordinates_re, orthogonal_coordinate_projection L i u hu]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, PiLp.toLp_apply]
  · rw [complexOrthogonalCoordinates_im, orthogonal_coordinate_projection L i u hu]
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, PiLp.toLp_apply]

lemma exists_orthogonal_unit_direction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    ∃ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      L.symm (EuclideanSpace.single i 1) = u := by
  let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (Submodule.span ℝ {EuclideanSpace.single i 1 - u})ᗮ
  refine ⟨K.reflection, ?_⟩
  rw [Submodule.reflection_symm]
  exact Submodule.reflection_sub (by rw [EuclideanSpace.norm_single, norm_one, hu])

lemma complexGaussian_unit_projection_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    Measure.map (fun x : ι → ℂ => ∑ j, (u j : ℂ) * x j)
      (Measure.pi (fun _ : ι => gaussianMeasure)) = gaussianMeasure := by
  obtain ⟨L, hL⟩ := exists_orthogonal_unit_direction i u hu
  have heq : (fun x : ι → ℂ => ∑ j, (u j : ℂ) * x j) =
      fun x => complexOrthogonalCoordinates L x i :=
    funext (fun x => (complex_orthogonal_coordinate_projection L i u hL x).symm)
  rw [heq]
  exact complexGaussian_orthogonal_coordinate_law L i

end LogEnergyPilot.Theorem12
