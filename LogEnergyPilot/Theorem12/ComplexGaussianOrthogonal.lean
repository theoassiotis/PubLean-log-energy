import LogEnergyPilot.Theorem12.GaussianOrthogonal
import Mathlib.MeasureTheory.Constructions.Pi

/-! Orthogonal invariance of a finite circular complex Ginibre array. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Split a complex array into its real and imaginary arrays. -/
def complexArrayCoordinates (ι : Type*) : (ι → ℂ) ≃ᵐ (ι → ℝ) × (ι → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivRealProd)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)

lemma complexArrayCoordinates_law (ι : Type*) [Fintype ι] :
    Measure.map (complexArrayCoordinates ι) (Measure.pi (fun _ : ι => gaussianMeasure)) =
      (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))).prod
        (Measure.pi (fun _ : ι => gaussianReal 0 (1 / 2))) := by
  let e := MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivRealProd)
  let d := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have he : Measure.map e (Measure.pi (fun _ : ι => gaussianMeasure)) =
      Measure.pi (fun _ : ι => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := by
    change Measure.map (fun x : ι → ℂ => fun i => Complex.measurableEquivRealProd (x i)) _ = _
    rw [Measure.pi_map_pi (fun _ => Complex.measurableEquivRealProd.measurable.aemeasurable)]
    simp only [gaussianMeasure_map_coordinates]
  change Measure.map (d ∘ e) _ = _
  rw [← Measure.map_map d.measurable e.measurable, he]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 (1 / 2)) (fun _ => gaussianReal 0 (1 / 2))).map_eq

/-- Apply the same real orthogonal transformation to the real and imaginary coordinates. -/
def complexOrthogonalCoordinates {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) : (ι → ℂ) → (ι → ℂ) :=
  (complexArrayCoordinates ι).symm ∘
    Prod.map (orthogonalCoordinates L) (orthogonalCoordinates L) ∘ complexArrayCoordinates ι

lemma measurable_complexOrthogonalCoordinates {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    Measurable (complexOrthogonalCoordinates L) :=
  (complexArrayCoordinates ι).symm.measurable.comp
    (((measurable_orthogonalCoordinates L).prodMap (measurable_orthogonalCoordinates L)).comp
      (complexArrayCoordinates ι).measurable)

lemma complexGaussian_orthogonal_law {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    Measure.map (complexOrthogonalCoordinates L) (Measure.pi (fun _ : ι => gaussianMeasure)) =
      Measure.pi (fun _ : ι => gaussianMeasure) := by
  unfold complexOrthogonalCoordinates
  rw [← Measure.map_map (complexArrayCoordinates ι).symm.measurable
    (((measurable_orthogonalCoordinates L).prodMap (measurable_orthogonalCoordinates L)).comp
      (complexArrayCoordinates ι).measurable),
    ← Measure.map_map ((measurable_orthogonalCoordinates L).prodMap (measurable_orthogonalCoordinates L))
      (complexArrayCoordinates ι).measurable,
    complexArrayCoordinates_law,
    ← Measure.map_prod_map _ _ (measurable_orthogonalCoordinates L) (measurable_orthogonalCoordinates L),
    realGaussian_coordinates_orthogonal_law,
    ← complexArrayCoordinates_law]
  exact MeasurableEquiv.map_symm_map (complexArrayCoordinates ι)

lemma complexGaussian_orthogonal_coordinate_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (i : ι) :
    Measure.map (fun x => complexOrthogonalCoordinates L x i)
      (Measure.pi (fun _ : ι => gaussianMeasure)) = gaussianMeasure := by
  rw [show (fun x => complexOrthogonalCoordinates L x i) =
    (Function.eval i) ∘ complexOrthogonalCoordinates L from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_complexOrthogonalCoordinates L),
    complexGaussian_orthogonal_law]
  exact (measurePreserving_eval (fun _ : ι => gaussianMeasure) i).map_eq

lemma complexGaussian_orthogonal_coordinates_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    iIndepFun (fun i x => complexOrthogonalCoordinates L x i)
      (Measure.pi (fun _ : ι => gaussianMeasure)) := by
  have hm (i : ι) : AEMeasurable (fun x => complexOrthogonalCoordinates L x i)
      (Measure.pi (fun _ : ι => gaussianMeasure)) :=
    ((measurable_pi_apply i).comp (measurable_complexOrthogonalCoordinates L)).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm, complexGaussian_orthogonal_law]
  simp only [complexGaussian_orthogonal_coordinate_law]

end LogEnergyPilot.Theorem12
