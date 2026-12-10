import LogEnergyPilot.Theorem11.Empirical

/-! Measurability supplied directly by the entry random variables. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

instance matrixMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ))

instance matrixBorelSpace (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))


lemma measurable_normalizedMatrix {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) (n : ℕ+) :
    Measurable (normalizedMatrix W n) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (hW ⟨(min i.val j.val, max i.val j.val), min_le_max⟩).div_const _

lemma measurable_normalizedMatrix_subtype {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) (n : ℕ+) :
    Measurable (fun ω => (⟨normalizedMatrix W n ω, normalizedMatrix_isHermitian W n ω⟩ :
      {A : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ // A.IsHermitian})) :=
  (measurable_normalizedMatrix W hW n).subtype_mk

lemma measurable_eigenvalue_one {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) (k : Fin 1) :
    Measurable (eigenvalue W 1 k) := by
  have heq : eigenvalue W 1 k = W ⟨(0, 0), le_rfl⟩ :=
    funext fun ω => eigenvalue_one W k ω
  rw [heq]
  exact hW _

end LogEnergyPilot.Theorem11
