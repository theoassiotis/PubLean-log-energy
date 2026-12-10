import LogEnergyPilot.Theorem12.EntryLaw
import Mathlib.MeasureTheory.Constructions.Pi

/-! A law-preserving Bernoulli/Ginibre realization for each source matrix.
No coupling across dimensions or noise scales is assumed. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- The canonical entry map on one independent Bernoulli/Gaussian pair. -/
def pairedEntry (ε : NoiseScale) (p : ℝ × ℂ) : ℂ :=
  ((p.1 : ℂ) + (ε.val : ℂ) * p.2) / (Real.sqrt (1 + ε.val ^ 2) : ℂ)

lemma measurable_pairedEntry (ε : NoiseScale) : Measurable (pairedEntry ε) := by
  unfold pairedEntry
  fun_prop

lemma pairedEntry_law (ε : NoiseScale) :
    Measure.map (pairedEntry ε) (bernoulliMeasure.prod gaussianMeasure) =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (entryDensity ε z)) := by
  have h := regularizedEntry_law (bernoulliMeasure.prod gaussianMeasure) Prod.fst Prod.snd
    measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id)
    (by simp only [Measure.map_fst_prod, measure_univ, one_smul])
    (by simp only [Measure.map_snd_prod, measure_univ, one_smul]) ε
  exact h

/-- Entrywise regularization of separate finite arrays. -/
def separatedEntries {ι : Type*} (ε : NoiseScale) (p : (ι → ℝ) × (ι → ℂ)) : ι → ℂ :=
  fun i => pairedEntry ε (p.1 i, p.2 i)

lemma measurable_separatedEntries {ι : Type*} (ε : NoiseScale) :
    Measurable (separatedEntries (ι := ι) ε) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pairedEntry ε).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

lemma paired_array_entry_law {ι : Type*} [Fintype ι] (ε : NoiseScale) :
    Measure.map (fun p : ι → ℝ × ℂ => fun i => pairedEntry ε (p i))
      (Measure.pi (fun _ : ι => bernoulliMeasure.prod gaussianMeasure)) =
      Measure.pi (fun _ : ι => (volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (entryDensity ε z))) := by
  rw [Measure.pi_map_pi (fun _ => (measurable_pairedEntry ε).aemeasurable)]
  simp only [pairedEntry_law]

lemma separated_array_entry_law {ι : Type*} [Fintype ι] (ε : NoiseScale) :
    Measure.map (separatedEntries (ι := ι) ε)
      ((Measure.pi (fun _ : ι => bernoulliMeasure)).prod
        (Measure.pi (fun _ : ι => gaussianMeasure))) =
      Measure.pi (fun _ : ι => (volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (entryDensity ε z))) := by
  have hs := (measurePreserving_arrowProdEquivProdArrow ℝ ℂ ι
    (fun _ => bernoulliMeasure) (fun _ => gaussianMeasure)).map_eq
  rw [← hs, Measure.map_map (measurable_separatedEntries ε)
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℂ ι).measurable]
  exact paired_array_entry_law ε

lemma canonical_arrays_independent {ι : Type*} [Fintype ι] :
    IndepFun (Prod.fst : (ι → ℝ) × (ι → ℂ) → (ι → ℝ)) Prod.snd
      ((Measure.pi (fun _ : ι => bernoulliMeasure)).prod
        (Measure.pi (fun _ : ι => gaussianMeasure))) :=
  indepFun_prod measurable_id measurable_id

lemma canonical_bernoulli_coordinates_independent {ι : Type*} [Fintype ι] :
    iIndepFun (fun i : ι => fun p : ι → ℝ => p i)
      (Measure.pi (fun _ : ι => bernoulliMeasure)) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

lemma canonical_gaussian_coordinates_independent {ι : Type*} [Fintype ι] :
    iIndepFun (fun i : ι => fun p : ι → ℂ => p i)
      (Measure.pi (fun _ : ι => gaussianMeasure)) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- Exact source-matrix law transfer to independent Bernoulli and Ginibre arrays. -/
theorem matrix_law_canonical_arrays {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (hiA : iIndepFun (fun ij : Fin (n : ℕ) × Fin (n : ℕ) => fun ω => A n ε ω ij.1 ij.2) P)
    (hlA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measure.map (fun ω => A n ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P) :
    Measure.map (fun ω => fun ij : Fin (n : ℕ) × Fin (n : ℕ) => A n ε ω ij.1 ij.2) P =
      Measure.map (separatedEntries ε)
        ((Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure)).prod
          (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => gaussianMeasure))) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun ij => (hA ij).aemeasurable)).mp hiA,
    separated_array_entry_law]
  congr 1
  funext ij
  rw [hlA ij, regularizedEntry_law P X G hX hG hind hlX hlG ε]

end LogEnergyPilot.Theorem12
