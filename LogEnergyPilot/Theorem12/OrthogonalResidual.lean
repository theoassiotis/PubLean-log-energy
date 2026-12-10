import LogEnergyPilot.Theorem12.GaussianProjection

/-! The scalar Gaussian projection is independent of the orthogonal residual. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma complexOrthogonalCoordinates_sub {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x y : ι → ℂ) :
    complexOrthogonalCoordinates L (x - y) = complexOrthogonalCoordinates L x - complexOrthogonalCoordinates L y := by
  funext i
  apply Complex.ext
  · simp only [Pi.sub_apply, Complex.sub_re, complexOrthogonalCoordinates_re]
    change L (WithLp.toLp 2 (fun j => (x j).re) - WithLp.toLp 2 (fun j => (y j).re)) i = _
    rw [L.map_sub]
    rfl
  · simp only [Pi.sub_apply, Complex.sub_im, complexOrthogonalCoordinates_im]
    change L (WithLp.toLp 2 (fun j => (x j).im) - WithLp.toLp 2 (fun j => (y j).im)) i = _
    rw [L.map_sub]
    rfl

lemma complexOrthogonalCoordinates_inverse {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : ι → ℂ) :
    complexOrthogonalCoordinates L.symm (complexOrthogonalCoordinates L x) = x := by
  funext i
  apply Complex.ext
  · simp only [complexOrthogonalCoordinates_re]
    change L.symm (L (WithLp.toLp 2 (fun j => (x j).re))) i = _
    rw [L.symm_apply_apply]
    rfl
  · simp only [complexOrthogonalCoordinates_im]
    change L.symm (L (WithLp.toLp 2 (fun j => (x j).im))) i = _
    rw [L.symm_apply_apply]
    rfl

lemma complexOrthogonalCoordinates_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι) (c : ℂ) :
    complexOrthogonalCoordinates L (Pi.single i c) =
      fun j => ((L (EuclideanSpace.single i 1)) j : ℂ) * c := by
  have hre : WithLp.toLp 2 (fun j => ((Pi.single i c : ι → ℂ) j).re) =
      c.re • (EuclideanSpace.single i 1 : EuclideanSpace ℝ ι) := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply, EuclideanSpace.single_apply, h]
  have him : WithLp.toLp 2 (fun j => ((Pi.single i c : ι → ℂ) j).im) =
      c.im • (EuclideanSpace.single i 1 : EuclideanSpace ℝ ι) := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply, EuclideanSpace.single_apply, h]
  funext j
  apply Complex.ext
  · rw [complexOrthogonalCoordinates_re, hre, L.map_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_comm _ _
  · rw [complexOrthogonalCoordinates_im, him, L.map_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_comm _ _

lemma update_zero_eq_sub_single {ι : Type*} [DecidableEq ι] (x : ι → ℂ) (i : ι) :
    Function.update x i 0 = x - Pi.single i (x i) := by
  funext j
  by_cases h : j = i <;> simp [Function.update, h]

lemma orthogonal_residual_reconstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι)
    (u : EuclideanSpace ℝ ι) (hu : L.symm (EuclideanSpace.single i 1) = u) (x : ι → ℂ) :
    complexOrthogonalCoordinates L.symm (Function.update (complexOrthogonalCoordinates L x) i 0) =
      fun j => x j - (u j : ℂ) * (∑ k, (u k : ℂ) * x k) := by
  rw [update_zero_eq_sub_single, complexOrthogonalCoordinates_sub,
    complexOrthogonalCoordinates_inverse, complexOrthogonalCoordinates_single, hu,
    complex_orthogonal_coordinate_projection L i u hu]
  rfl

lemma indep_coordinate_update_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (f : ι → Ω → ℂ) (hi : iIndepFun f P) (hf : ∀ i, Measurable (f i)) (i : ι) :
    IndepFun (f i) (fun ω => Function.update (fun j => f j ω) i 0) P := by
  let S : Finset ι := {i}
  let T : Finset ι := Finset.univ.erase i
  let g : (T → ℂ) → (ι → ℂ) := fun x j => if h : j = i then 0 else x ⟨j, by simp [T, h]⟩
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j = i
    · simp only [g, dif_pos h]
      exact measurable_const
    · simp only [g, dif_neg h]
      exact measurable_pi_apply _
  have hST : Disjoint S T := by simp [S, T]
  have hind := (hi.indepFun_finset S T hST hf).comp
    (measurable_pi_apply (⟨i, by simp [S]⟩ : S)) hg
  convert hind using 1
  funext ω j
  by_cases h : j = i <;> simp [g, Function.update, h]

/-- The complete scalar/residual independence statement for an arbitrary real unit direction. -/
theorem complexGaussian_projection_indep_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    IndepFun (fun x : ι → ℂ => ∑ j, (u j : ℂ) * x j)
      (fun x : ι → ℂ => fun j => x j - (u j : ℂ) * (∑ k, (u k : ℂ) * x k))
      (Measure.pi (fun _ : ι => gaussianMeasure)) := by
  obtain ⟨L, hL⟩ := exists_orthogonal_unit_direction i u hu
  have hi := complexGaussian_orthogonal_coordinates_independent L
  have hm (j : ι) : Measurable (fun x => complexOrthogonalCoordinates L x j) :=
    (measurable_pi_apply j).comp (measurable_complexOrthogonalCoordinates L)
  have hind := (indep_coordinate_update_zero _ _ hi hm i).comp measurable_id
    (measurable_complexOrthogonalCoordinates L.symm)
  have hp : (fun x : ι → ℂ => complexOrthogonalCoordinates L x i) =
      fun x => ∑ j, (u j : ℂ) * x j :=
    funext (complex_orthogonal_coordinate_projection L i u hL)
  have hr : (fun x : ι → ℂ => complexOrthogonalCoordinates L.symm
      (Function.update (complexOrthogonalCoordinates L x) i 0)) =
      fun x j => x j - (u j : ℂ) * (∑ k, (u k : ℂ) * x k) :=
    funext (orthogonal_residual_reconstruction L i u hL)
  change IndepFun (fun x => complexOrthogonalCoordinates L x i)
    (fun x => complexOrthogonalCoordinates L.symm
      (Function.update (complexOrthogonalCoordinates L x) i 0)) _ at hind
  rwa [hp, hr] at hind

end LogEnergyPilot.Theorem12
