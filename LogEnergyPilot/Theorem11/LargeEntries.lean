import LogEnergyPilot.Theorem11.Entries

/-! The positive-probability three-large-entries event in dimension two. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

local notation "u00" => (⟨(0, 0), by decide⟩ : UpperIndex)
local notation "u01" => (⟨(0, 1), by decide⟩ : UpperIndex)
local notation "u11" => (⟨(1, 1), by decide⟩ : UpperIndex)

/-- The exact event A used in the proof of Theorem 1.1. -/
def largeEntriesEvent {Ω : Type*} (W : UpperIndex → Ω → ℝ) : Set Ω :=
  {ω | W u00 ω ∈ Ioo (3 / 2 : ℝ) 2 ∧ W u01 ω ∈ Ioo (3 / 2 : ℝ) 2 ∧
    W u11 ω ∈ Ioo (3 / 2 : ℝ) 2}

lemma measurableSet_largeEntriesEvent {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) :
    MeasurableSet (largeEntriesEvent W) :=
  ((hW u00) measurableSet_Ioo).inter
    (((hW u01) measurableSet_Ioo).inter ((hW u11) measurableSet_Ioo))

lemma largeEntriesEvent_measure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) :
    P (largeEntriesEvent W) = (semicircleMeasure (Ioo (3 / 2 : ℝ) 2)) ^ 3 := by
  classical
  let S : Finset UpperIndex := {u00, u01, u11}
  have h := hIndep.measure_inter_preimage_eq_mul S
    (sets := fun _ => Ioo (3 / 2 : ℝ) 2) (fun _ _ => measurableSet_Ioo)
  have hm (u : UpperIndex) : P (W u ⁻¹' Ioo (3 / 2 : ℝ) 2) =
      semicircleMeasure (Ioo (3 / 2 : ℝ) 2) := by
    rw [← Measure.map_apply (hW u) measurableSet_Ioo, hlaw u]
  have hevent : (⋂ u ∈ S, W u ⁻¹' Ioo (3 / 2 : ℝ) 2) = largeEntriesEvent W := by
    ext ω
    simp [S, largeEntriesEvent]
  rw [hevent] at h
  simp only [S, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, Nat.zero_ne_one,
    and_false, false_and, false_or, not_false_eq_true, hm] at h
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h

lemma largeEntriesEvent_real_measure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) :
    P.real (largeEntriesEvent W) = p0 ^ 3 := by
  rw [Measure.real, largeEntriesEvent_measure P W hW hIndep hlaw, ENNReal.toReal_pow]
  rfl

lemma largeEntriesEvent_real_measure_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) :
    0 < P.real (largeEntriesEvent W) := by
  rw [largeEntriesEvent_real_measure P W hW hIndep hlaw]
  exact pow_pos p0_pos 3

end LogEnergyPilot.Theorem11
