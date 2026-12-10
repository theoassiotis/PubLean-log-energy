import LogEnergyPilot.Theorem12.Scalars

/-! The two-atom entry law: normalization, all moments, mean zero and variance one. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

instance bernoulli_isProbabilityMeasure : IsProbabilityMeasure bernoulliMeasure := by
  constructor
  norm_num [bernoulliMeasure, commonMass, rareMass, Measure.add_apply, Measure.smul_apply]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 255 / 256)
    (by norm_num : (0 : ℝ) ≤ 1 / 256)]
  norm_num

lemma integrable_bernoulli (f : ℝ → ℝ) : Integrable f bernoulliMeasure := by
  rw [bernoulliMeasure, integrable_add_measure]
  exact ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩

lemma integral_bernoulli (f : ℝ → ℝ) :
    (∫ x, f x ∂bernoulliMeasure) =
      commonMass * f (-1 / Real.sqrt 255) + rareMass * f (Real.sqrt 255) := by
  have h₁ : Integrable f (ENNReal.ofReal commonMass • Measure.dirac (-1 / Real.sqrt 255)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h₂ : Integrable f (ENNReal.ofReal rareMass • Measure.dirac (Real.sqrt 255)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliMeasure, integral_add_measure h₁ h₂]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal commonMass_pos.le, ENNReal.toReal_ofReal rareMass_pos.le]

lemma integral_bernoulli_id : (∫ x : ℝ, x ∂bernoulliMeasure) = 0 := by
  rw [integral_bernoulli]
  change (255 / 256 : ℝ) * (-1 / Real.sqrt 255) + (1 / 256) * Real.sqrt 255 = 0
  have hs : 0 < Real.sqrt 255 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hs.ne']
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255)]

lemma integral_bernoulli_sq : (∫ x : ℝ, x ^ 2 ∂bernoulliMeasure) = 1 := by
  rw [integral_bernoulli]
  change (255 / 256 : ℝ) * (-1 / Real.sqrt 255) ^ 2 + (1 / 256) * Real.sqrt 255 ^ 2 = 1
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255)]
  norm_num

lemma bernoulli_entry_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) (hlaw : Measure.map X P = bernoulliMeasure) :
    Integrable X P ∧ (∫ ω, X ω ∂P) = 0 ∧
      Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) = 1 := by
  have hi : Integrable (fun x : ℝ => x) (Measure.map X P) := by rw [hlaw]; exact integrable_bernoulli _
  have hsq : Integrable (fun x : ℝ => x ^ 2) (Measure.map X P) := by rw [hlaw]; exact integrable_bernoulli _
  refine ⟨hi.comp_measurable hX, ?_, hsq.comp_measurable hX, ?_⟩
  · calc
      _ = ∫ x : ℝ, x ∂Measure.map X P :=
        (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := by rw [hlaw, integral_bernoulli_id]
  · rw [← integral_map hX.aemeasurable (continuous_pow 2).aestronglyMeasurable, hlaw, integral_bernoulli_sq]

lemma integrable_bernoulli_entry_pow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) (hlaw : Measure.map X P = bernoulliMeasure) (k : ℕ) :
    Integrable (fun ω => |X ω| ^ k) P := by
  have hi : Integrable (fun x : ℝ => |x| ^ k) (Measure.map X P) := by
    rw [hlaw]
    exact integrable_bernoulli _
  exact hi.comp_measurable hX

end LogEnergyPilot.Theorem12
