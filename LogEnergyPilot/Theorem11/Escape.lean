import LogEnergyPilot.Theorem11.LargeEntries
import LogEnergyPilot.Theorem11.Empirical

/-! The dimension-two eigenvalue escape and the corresponding positive mean mass. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma det_scalar_sub_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (Matrix.scalar ι t - A).det = ∏ k, (t - hA.eigenvalues k) := by
  rw [← Matrix.eval_charpoly, hA.charpoly_eq]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, RCLike.ofReal_real_eq_id, id_eq]

lemma exists_eigenvalue_gt_of_det_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ)
    (hdet : (Matrix.scalar ι t - A).det < 0) : ∃ k, t < hA.eigenvalues k := by
  by_contra! h
  rw [det_scalar_sub_eq_prod hA t] at hdet
  have hn := Finset.prod_nonneg (fun k (_ : k ∈ (Finset.univ : Finset ι)) =>
    sub_nonneg.mpr (h k))
  exact (not_lt_of_ge hn) hdet

lemma largeEntriesEvent_det_neg {Ω : Type*} (W : UpperIndex → Ω → ℝ) (ω : Ω)
    (hω : ω ∈ largeEntriesEvent W) :
    (Matrix.scalar (Fin ((2 : ℕ+) : ℕ)) (3 / Real.sqrt 2) - normalizedMatrix W 2 ω).det < 0 := by
  let x := W ⟨(0, 0), le_rfl⟩ ω
  let y := W ⟨(0, 1), by decide⟩ ω
  let z := W ⟨(1, 1), le_rfl⟩ ω
  change x ∈ Ioo (3 / 2 : ℝ) 2 ∧ y ∈ Ioo (3 / 2 : ℝ) 2 ∧
    z ∈ Ioo (3 / 2 : ℝ) 2 at hω
  have hdet : (Matrix.scalar (Fin ((2 : ℕ+) : ℕ)) (3 / Real.sqrt 2) - normalizedMatrix W 2 ω).det =
      ((3 - x) * (3 - z) - y ^ 2) / 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, normalizedMatrix,
      symmetricEntry, Fin.val_zero, Fin.val_one, PNat.val_ofNat, Nat.cast_ofNat,
      min_self, max_self, Nat.zero_min, Nat.min_zero, Nat.zero_max, Nat.max_zero,
      Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, zero_sub]
    change (3 / Real.sqrt 2 - x / Real.sqrt 2) *
      (3 / Real.sqrt 2 - z / Real.sqrt 2) - (-(y / Real.sqrt 2)) * (-(y / Real.sqrt 2)) = _
    simp only [← neg_div]
    rw [← sub_div, ← sub_div, div_mul_div_comm, div_mul_div_comm, neg_mul_neg,
      ← sub_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hdet]
  have hzpos : 0 < 3 - z := by linarith only [hω.2.2.2]
  have hprod : (3 - x) * (3 - z) < (3 / 2 : ℝ) * (3 / 2 : ℝ) := by
    exact mul_lt_mul (by linarith only [hω.1.1]) (by linarith only [hω.2.2.1])
      hzpos (by norm_num)
  nlinarith [hω.2.1.1]

lemma largeEntriesEvent_eigenvalue_gt {Ω : Type*} (W : UpperIndex → Ω → ℝ) (ω : Ω)
    (hω : ω ∈ largeEntriesEvent W) :
    ∃ k : Fin ((2 : ℕ+) : ℕ), 3 / Real.sqrt 2 < eigenvalue W 2 k ω :=
  exists_eigenvalue_gt_of_det_neg (normalizedMatrix_isHermitian W 2 ω) _
    (largeEntriesEvent_det_neg W ω hω)


lemma empiricalMeasure_escape_lower {Ω : Type*} (W : UpperIndex → Ω → ℝ) (ω : Ω)
    (hω : ω ∈ largeEntriesEvent W) :
    (2 : ℝ≥0∞)⁻¹ ≤ empiricalMeasure W 2 ω (Ioi (3 / Real.sqrt 2)) := by
  obtain ⟨k, hk⟩ := largeEntriesEvent_eigenvalue_gt W ω hω
  rw [empiricalMeasure_apply W 2 ω _ measurableSet_Ioi]
  simp only [PNat.val_ofNat, Nat.cast_ofNat]
  have hsum : (1 : ℝ≥0∞) ≤ ∑ j : Fin ((2 : ℕ+) : ℕ),
      (Ioi (3 / Real.sqrt 2)).indicator (fun _ : ℝ => (1 : ℝ≥0∞))
        (eigenvalue W 2 j ω) := by
    calc
      _ = (Ioi (3 / Real.sqrt 2)).indicator (fun _ : ℝ => (1 : ℝ≥0∞))
          (eigenvalue W 2 k ω) :=
        (indicator_of_mem (show eigenvalue W 2 k ω ∈ Ioi (3 / Real.sqrt 2) from hk) _).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin ((2 : ℕ+) : ℕ) =>
        (Ioi (3 / Real.sqrt 2)).indicator (fun _ : ℝ => (1 : ℝ≥0∞))
          (eigenvalue W 2 j ω)) (fun _ _ => zero_le _) (Finset.mem_univ k)
  simpa only [mul_one] using mul_le_mul_left' hsum (2 : ℝ≥0∞)⁻¹

lemma meanMeasure_escape_lower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W 2 ω B ∂P) :
    (2 : ℝ≥0∞)⁻¹ * (semicircleMeasure (Ioo (3 / 2 : ℝ) 2)) ^ 3 ≤
      ρ (Ioi (3 / Real.sqrt 2)) := by
  calc
    _ = ∫⁻ ω, (largeEntriesEvent W).indicator (fun _ : Ω => (2 : ℝ≥0∞)⁻¹) ω ∂P := by
      rw [lintegral_indicator_const (measurableSet_largeEntriesEvent W hW),
        largeEntriesEvent_measure P W hW hIndep hlaw]
    _ ≤ ∫⁻ ω, empiricalMeasure W 2 ω (Ioi (3 / Real.sqrt 2)) ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ largeEntriesEvent W
      · rw [indicator_of_mem hω]
        exact empiricalMeasure_escape_lower W ω hω
      · rw [indicator_of_notMem hω]
        exact zero_le _
    _ = _ := (hρ _ measurableSet_Ioi).symm

lemma meanMeasure_escape_real_lower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W 2 ω B ∂P) :
    p0 ^ 3 / 2 ≤ ρ.real (Ioi (3 / Real.sqrt 2)) := by
  letI := meanMeasure_isProbabilityMeasure P W 2 ρ hρ
  have h := ENNReal.toReal_mono (measure_lt_top ρ _).ne
    (meanMeasure_escape_lower P W hW hIndep hlaw ρ hρ)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_pow] at h
  change (2 : ℝ)⁻¹ * p0 ^ 3 ≤ _ at h
  simpa only [div_eq_mul_inv, mul_comm] using h

lemma meanMeasure_escape_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : UpperIndex → Ω → ℝ)
    (hW : ∀ u, Measurable (W u)) (hIndep : iIndepFun W P)
    (hlaw : ∀ u, Measure.map (W u) P = semicircleMeasure) (ρ : Measure ℝ)
    (hρ : ∀ B : Set ℝ, MeasurableSet B → ρ B = ∫⁻ ω, empiricalMeasure W 2 ω B ∂P) :
    0 < ρ (Ioi 2) := by
  have hpos : 0 < ρ.real (Ioi (3 / Real.sqrt 2)) :=
    (div_pos (pow_pos p0_pos 3) (by norm_num)).trans_le
      (meanMeasure_escape_real_lower P W hW hIndep hlaw ρ hρ)
  have hmass : 0 < ρ (Ioi (3 / Real.sqrt 2)) := by
    by_contra! hzero
    have hz : ρ (Ioi (3 / Real.sqrt 2)) = 0 := le_antisymm hzero (zero_le _)
    change 0 < (ρ (Ioi (3 / Real.sqrt 2))).toReal at hpos
    rw [hz, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl _ hpos)
  exact hmass.trans_le (measure_mono (fun x hx => eigenvalueThreshold_gt_two.trans hx))

end LogEnergyPilot.Theorem11
