import LogEnergyPilot.Theorem11.Model

/-! Empirical spectral probabilities and existence/uniqueness of their mean measures. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma empiricalMeasure_apply {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (ω : Ω) (B : Set ℝ) (hB : MeasurableSet B) :
    empiricalMeasure W n ω B = (n : ℝ≥0∞)⁻¹ *
      ∑ k : Fin (n : ℕ), B.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (eigenvalue W n k ω) := by
  simp only [empiricalMeasure, Measure.smul_apply, Measure.finset_sum_apply,
    Measure.dirac_apply' _ hB, smul_eq_mul]
  rfl

instance empiricalMeasure_isProbabilityMeasure {Ω : Type*} (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (ω : Ω) : IsProbabilityMeasure (empiricalMeasure W n ω) := by
  constructor
  rw [empiricalMeasure_apply W n ω univ MeasurableSet.univ]
  simp only [indicator_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  apply ENNReal.inv_mul_cancel
  · exact_mod_cast n.pos.ne'
  · exact ENNReal.natCast_ne_top _

lemma measurable_empiricalMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (n : ℕ+)
    (hEig : ∀ k, Measurable (eigenvalue W n k)) (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (fun ω => empiricalMeasure W n ω B) := by
  simp_rw [empiricalMeasure_apply W n _ B hB]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_const.indicator hB).comp (hEig k))

/-- A measurable empirical spectral family has a unique mean measure.
The eigenvalue-measurability premise is an internal dependency, not a premise of Theorem 1.1. -/
lemma exists_unique_meanMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (n : ℕ+)
    (hEig : ∀ k, Measurable (eigenvalue W n k)) :
    ∃! ρ : Measure ℝ, ∀ (B : Set ℝ), MeasurableSet B →
      ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P := by
  let ρ : Measure ℝ := Measure.ofMeasurable
    (fun B _ => ∫⁻ ω, empiricalMeasure W n ω B ∂P)
    (by simp only [measure_empty, lintegral_zero])
    (by
      intro B hB hdisj
      simp_rw [measure_iUnion hdisj hB]
      exact lintegral_tsum (fun i => (measurable_empiricalMeasure_apply W n hEig (B i) (hB i)).aemeasurable))
  refine ⟨ρ, ?_, ?_⟩
  · intro B hB
    exact Measure.ofMeasurable_apply B hB
  · intro ν hν
    apply Measure.ext
    intro B hB
    have hmean : ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P :=
      Measure.ofMeasurable_apply B hB
    exact (hν B hB).trans hmean.symm

lemma meanMeasure_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (n : ℕ+) (ρ : Measure ℝ)
    (hρ : ∀ (B : Set ℝ), MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    IsProbabilityMeasure ρ := by
  constructor
  rw [hρ univ MeasurableSet.univ]
  simp only [measure_univ, lintegral_const, mul_one]

lemma eigenvalue_one {Ω : Type*} (W : UpperIndex → Ω → ℝ) (k : Fin 1) (ω : Ω) :
    eigenvalue W 1 k ω = W ⟨(0, 0), le_rfl⟩ ω := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  have htrace := (normalizedMatrix_isHermitian W 1 ω).trace_eq_sum_eigenvalues
  simpa only [eigenvalue, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
    normalizedMatrix, symmetricEntry, Fin.val_zero, min_self, max_self,
    PNat.val_ofNat, Nat.cast_one, Real.sqrt_one, div_one] using htrace.symm


lemma empiricalMeasure_one {Ω : Type*} (W : UpperIndex → Ω → ℝ) (ω : Ω) :
    empiricalMeasure W 1 ω = Measure.dirac (W ⟨(0, 0), le_rfl⟩ ω) := by
  apply Measure.ext
  intro B hB
  rw [empiricalMeasure_apply W 1 ω B hB, Measure.dirac_apply' _ hB]
  simp only [PNat.val_ofNat, Nat.cast_one, inv_one, Fin.sum_univ_one,
    eigenvalue_one, one_mul]
  rfl

lemma meanMeasure_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W 1 ω B ∂P) :
    ρ = semicircleMeasure := by
  apply Measure.ext
  intro B hB
  rw [hρ B hB]
  simp_rw [empiricalMeasure_one, Measure.dirac_apply' _ hB]
  change (∫⁻ ω, B.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
    (W ⟨(0, 0), le_rfl⟩ ω) ∂P) = _
  rw [lintegral_indicator_const_comp (hW _) hB, one_mul,
    ← Measure.map_apply (hW _) hB, hlaw]

end LogEnergyPilot.Theorem11
