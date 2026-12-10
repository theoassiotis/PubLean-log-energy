import LogEnergyPilot.Theorem12.GinibreDecomposition
import LogEnergyPilot.Theorem12.CanonicalArrays

/-! The scalar Ginibre component is independent of the residual and the entire Bernoulli array. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma indep_pair_with_external {Ω B E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure B) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → E) (g : Ω → F) (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g ν) :
    IndepFun (fun p : B × Ω => f p.2) (fun p : B × Ω => (g p.2, p.1)) (μ.prod ν) := by
  letI : IsProbabilityMeasure (Measure.map f ν) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Measure.map g ν) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind
  let J : B × Ω → E × (F × B) := fun p => (f p.2, (g p.2, p.1))
  have hJ : Measurable J := (hf.comp measurable_snd).prodMk
    ((hg.comp measurable_snd).prodMk measurable_fst)
  have hjoint : Measure.map J (μ.prod ν) = (Measure.map f ν).prod ((Measure.map g ν).prod μ) := by
    calc
      _ = Measure.map MeasurableEquiv.prodAssoc
          (Measure.map (Prod.map (fun ω => (f ω, g ω)) id) (Measure.map Prod.swap (μ.prod ν))) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) measurable_swap]
        rfl
      _ = _ := by
        rw [Measure.prod_swap, ← Measure.map_prod_map _ _ (hf.prodMk hg) measurable_id,
          Measure.map_id, hpair, Measure.prodAssoc_prod]
  have hl : Measure.map (fun p : B × Ω => f p.2) (μ.prod ν) = Measure.map f ν := by
    calc
      _ = Measure.map Prod.fst (Measure.map J (μ.prod ν)) := (Measure.map_map measurable_fst hJ).symm
      _ = _ := by rw [hjoint, Measure.map_fst_prod, measure_univ, one_smul]
  have hr : Measure.map (fun p : B × Ω => (g p.2, p.1)) (μ.prod ν) = (Measure.map g ν).prod μ := by
    calc
      _ = Measure.map Prod.snd (Measure.map J (μ.prod ν)) := (Measure.map_map measurable_snd hJ).symm
      _ = _ := by rw [hjoint, Measure.map_snd_prod, measure_univ, one_smul]
  have hfm : AEMeasurable (fun p : B × Ω => f p.2) (μ.prod ν) :=
    (hf.comp measurable_snd).aemeasurable
  have hgm : AEMeasurable (fun p : B × Ω => (g p.2, p.1)) (μ.prod ν) :=
    ((hg.comp measurable_snd).prodMk measurable_fst).aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map hfm hgm).mpr
  rw [hl, hr]
  exact hjoint

/-- Exactly the joint independence used for the scalar convolution in Section 4. -/
theorem ginibreScalar_indep_residual_bernoulli (n : ℕ+) :
    IndepFun
      (fun p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) => ginibreScalar n p.2)
      (fun p : ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) × ((Fin (n : ℕ) × Fin (n : ℕ)) → ℂ) => (ginibreResidual n p.2, p.1))
      ((Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure)).prod
        (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure))) :=
  indep_pair_with_external _ _ _ _ (measurable_ginibreScalar n) (measurable_ginibreResidual n)
    (ginibreScalar_indep_residual n)

end LogEnergyPilot.Theorem12
