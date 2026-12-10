import LogEnergyPilot.Theorem12.EnergyEstimates

/-! Section 2, Lemma 2.2: lower energy from masses in disjoint disks, including infinite energy. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma positiveKernel_lower_of_distance_le (p : ℂ × ℂ) (t : ℝ) (ht : 0 < t)
    (hp : ‖p.1 - p.2‖ ≤ t) :
    ENNReal.ofReal (Real.log (1 / t)) ≤ (logKernel p).toENNReal := by
  have heq : ENNReal.ofReal (Real.log (1 / t)) =
      (-ENNReal.log (ENNReal.ofReal t)).toENNReal := by
    rw [ENNReal.log_ofReal_of_pos ht, ← EReal.coe_neg, EReal.real_coe_toENNReal, one_div, Real.log_inv]
  rw [heq]
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr
    (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hp)))

lemma positiveEnergy_lower_disjoint_sets {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (D : ι → Set ℂ)
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (a : ℝ) (ha : 0 ≤ a)
    (hk : ∀ i (p : ℂ × ℂ), p ∈ D i ×ˢ D i → ENNReal.ofReal a ≤ (logKernel p).toENNReal) :
    ENNReal.ofReal (∑ i, (μ (D i)).toReal ^ 2 * a) ≤ positiveEnergy μ := by
  let U : Set (ℂ × ℂ) := ⋃ i, D i ×ˢ D i
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun i => (hD i).prod (hD i))
  have hprod : Pairwise (fun i j => Disjoint (D i ×ˢ D i) (D j ×ˢ D j)) :=
    fun i j hij => Set.disjoint_prod.mpr (Or.inl (hdisj hij))
  have hcoef : ENNReal.ofReal (∑ i, (μ (D i)).toReal ^ 2 * a) =
      ENNReal.ofReal a * (μ.prod μ) U := by
    dsimp only [U]
    rw [measure_iUnion hprod (fun i => (hD i).prod (hD i)), tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) ha), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.prod_prod, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ (D i))]
    ring
  rw [hcoef]
  calc
    _ = ∫⁻ p, U.indicator (fun _ => ENNReal.ofReal a) p ∂(μ.prod μ) :=
      (lintegral_indicator_const hU _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ U
      · rw [indicator_of_mem hp]
        obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact hk i p hi
      · rw [indicator_of_notMem hp]
        exact zero_le _

lemma positiveEnergy_lower_disjoint_closedBalls {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (c : ι → ℂ) (r : ℝ)
    (hr : 0 < r) (hrsmall : r < 1 / 2)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.closedBall (c i) r) (Metric.closedBall (c j) r))) :
    ENNReal.ofReal (∑ i, (μ (Metric.closedBall (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r))) ≤
      positiveEnergy μ := by
  have hlog : 0 ≤ Real.log (1 / (2 * r)) := Real.log_nonneg (by
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    linarith only [hrsmall])
  apply positiveEnergy_lower_disjoint_sets μ (fun i => Metric.closedBall (c i) r)
    (fun _ => Metric.isClosed_closedBall.measurableSet) hdisj _ hlog
  intro i p hp
  apply positiveKernel_lower_of_distance_le p (2 * r) (by positivity)
  have hdist : dist p.1 p.2 ≤ 2 * r := by
    have h₁ := Metric.mem_closedBall.mp hp.1
    have h₂ := Metric.mem_closedBall.mp hp.2
    calc
      _ ≤ dist p.1 (c i) + dist (c i) p.2 := dist_triangle _ _ _
      _ ≤ r + r := add_le_add h₁ (by simpa only [dist_comm] using h₂)
      _ = _ := by ring
  exact hdist

/-- Lemma 2.2 in extended-real form; the positive energy is allowed to be infinite. -/
theorem logarithmic_energy_disjoint_disks_lower {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ)
    (c : ι → ℂ) (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 2)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.closedBall (c i) r) (Metric.closedBall (c j) r))) :
    ((∑ i, (μ (Metric.closedBall (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r)) -
      ∫ z : ℂ, ‖z‖ ^ 2 ∂μ : ℝ) : EReal) ≤
      (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) := by
  have hlog : 0 ≤ Real.log (1 / (2 * r)) := Real.log_nonneg (by
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    linarith only [hrsmall])
  have hsum : 0 ≤ ∑ i, (μ (Metric.closedBall (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r)) :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) hlog)
  have hm : 0 ≤ ∫ z : ℂ, ‖z‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hp := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (positiveEnergy_lower_disjoint_closedBalls μ c r hr hrsmall hdisj)
  have hn := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (negativeEnergy_le μ hm2)
  rw [EReal.coe_ennreal_ofReal, max_eq_left hsum] at hp
  rw [EReal.coe_ennreal_ofReal, max_eq_left hm] at hn
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub hp hn

lemma real_energy_disjoint_disks_lower {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ)
    (e : ℝ) (he : (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) = (e : EReal))
    (c : ι → ℂ) (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 2)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.closedBall (c i) r) (Metric.closedBall (c j) r))) :
    (∑ i, (μ (Metric.closedBall (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r))) -
      ∫ z : ℂ, ‖z‖ ^ 2 ∂μ ≤ e := by
  have h := logarithmic_energy_disjoint_disks_lower μ hm2 c r hr hrsmall hdisj
  rw [he] at h
  exact EReal.coe_le_coe_iff.mp h

end LogEnergyPilot.Theorem12
