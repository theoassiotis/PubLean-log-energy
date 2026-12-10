import LogEnergyPilot.Theorem11.FiniteModel
import LogEnergyPilot.Theorem11.MeanMeasures

/-! Bounded densities of every mean spectral law, from the source array assumptions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma pi_semicircle_le_restrict {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => semicircleMeasure) ≤
      (ENNReal.ofReal (1 / Real.pi)) ^ Fintype.card ι •
        (volume : Measure (ι → ℝ)).restrict (Set.pi univ (fun _ => Icc (-2 : ℝ) 2)) := by
  classical
  rw [pi_semicircle_eq_withDensity]
  have hK : MeasurableSet (Set.pi univ (fun _ : ι => Icc (-2 : ℝ) 2)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  calc
    _ ≤ (volume : Measure (ι → ℝ)).withDensity
        ((Set.pi univ (fun _ : ι => Icc (-2 : ℝ) 2)).indicator
          (fun _ => (ENNReal.ofReal (1 / Real.pi)) ^ Fintype.card ι)) := by
      apply withDensity_mono
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ Set.pi univ (fun _ : ι => Icc (-2 : ℝ) 2)
      · rw [indicator_of_mem hx]
        calc
          (∏ i, semicircleDensity (x i)) ≤ ∏ _i : ι, ENNReal.ofReal (1 / Real.pi) :=
            Finset.prod_le_prod' (fun i _ => semicircleDensity_le (x i))
          _ = _ := by rw [Finset.prod_const, Finset.card_univ]
      · rw [indicator_of_notMem hx]
        apply le_of_eq
        apply Finset.prod_eq_zero_iff.mpr
        have hn : ∃ i, x i ∉ Icc (-2 : ℝ) 2 := by simpa only [mem_univ_pi, not_forall] using hx
        obtain ⟨i, hi⟩ := hn
        exact ⟨i, Finset.mem_univ i, semicircleDensity_eq_zero_of_not_mem hi⟩
    _ = _ := by rw [withDensity_indicator hK, withDensity_const]

lemma finiteEigenvalue_map_le {n : ℕ+} (k : Fin (n : ℕ)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      Measure.map (finiteEigenvalue n k) (Measure.pi (fun _ : FiniteUpper n => semicircleMeasure)) ≤
        C • (volume : Measure ℝ) := by
  let K : Set (FiniteUpper n → ℝ) := Set.pi univ (fun _ => Icc (-2 : ℝ) 2)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨D, hD, hbound⟩ := compact_translation_lintegral_bound (finiteEigenvalue n k)
    (measurable_finiteEigenvalue n k) (diagonalDirection n) (Real.sqrt (n : ℝ))⁻¹
    (inv_ne_zero hsqrt) (finiteEigenvalue_shift n k) K hK
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / Real.pi) ^ Fintype.card (FiniteUpper n)
  refine ⟨c * D, ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hD, ?_⟩
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply (measurable_finiteEigenvalue n k) hB, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ (c • (volume : Measure (FiniteUpper n → ℝ)).restrict K)
        (finiteEigenvalue n k ⁻¹' B) := pi_semicircle_le_restrict _
    _ = c * ∫⁻ x in K, B.indicator (fun _ => (1 : ℝ≥0∞)) (finiteEigenvalue n k x) := by
      rw [Measure.smul_apply, lintegral_indicator_const_comp (measurable_finiteEigenvalue n k) hB,
        one_mul, smul_eq_mul]
    _ ≤ c * (D * volume B) := mul_le_mul_left' (hbound B hB) c
    _ = _ := (mul_assoc _ _ _).symm

lemma eigenvalue_map_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+) (k : Fin (n : ℕ)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ Measure.map (eigenvalue W n k) P ≤ C • (volume : Measure ℝ) := by
  have heq : Measure.map (eigenvalue W n k) P = Measure.map (finiteEigenvalue n k)
      (Measure.pi (fun _ : FiniteUpper n => semicircleMeasure)) := by
    rw [← arrayCoordinates_law P W hW hIndep hlaw n,
      Measure.map_map (measurable_finiteEigenvalue n k) (measurable_arrayCoordinates W hW n)]
    congr 1
  rw [heq]
  exact finiteEigenvalue_map_le k

/-- Bounded density for each mean spectral law, with no spectral density estimate as a premise. -/
lemma meanMeasure_bounded_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (n : ℕ+) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W n ω B ∂P) :
    ∃ (f : ℝ → ℝ≥0∞) (M : ℝ≥0), AEMeasurable f (volume : Measure ℝ) ∧
      ρ = (volume : Measure ℝ).withDensity f ∧ (∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) := by
  classical
  choose C hC hdom using (fun k : Fin (n : ℕ) => eigenvalue_map_le P W hW hIndep hlaw n k)
  let D : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ * ∑ k, C k
  have hn : 0 < (n : ℝ≥0∞) := by exact_mod_cast n.pos
  have hD : D < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hn)
    (ENNReal.sum_lt_top.mpr (fun k _ => hC k))
  letI := meanMeasure_isProbabilityMeasure P W n ρ hρ
  apply exists_bounded_density_of_le_smul ρ D hD
  apply Measure.le_iff.mpr
  intro B hB
  rw [meanMeasure_eq_average_maps P W n (measurable_eigenvalue W hW n) ρ hρ,
    Measure.smul_apply, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ k, C k * volume B := by
      apply mul_le_mul_left'
      apply Finset.sum_le_sum
      intro k _
      exact hdom k B
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc]

end LogEnergyPilot.Theorem11
