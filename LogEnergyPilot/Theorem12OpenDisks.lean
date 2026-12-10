import LogEnergyPilot.Theorem12.DiskEnergyLower

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Lemma 2.2 of arXiv:2607.24170v2 for the paper's open disks. -/
theorem logarithmic_energy_disjoint_openDisks_lower {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hm2 : Integrable (fun z : ℂ => ‖z‖ ^ 2) μ)
    (c : ι → ℂ) (r : ℝ) (hr : 0 < r) (hrsmall : r < 1 / 2)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (c i) r) (Metric.ball (c j) r))) :
    ((∑ i, (μ (Metric.ball (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r)) -
      ∫ z : ℂ, ‖z‖ ^ 2 ∂μ : ℝ) : EReal) ≤
      (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) := by
  have hlog : 0 ≤ Real.log (1 / (2 * r)) := Real.log_nonneg (by
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
    linarith only [hrsmall])
  have hsum : 0 ≤ ∑ i, (μ (Metric.ball (c i) r)).toReal ^ 2 * Real.log (1 / (2 * r)) :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) hlog)
  have hpos := positiveEnergy_lower_disjoint_sets μ (fun i => Metric.ball (c i) r)
    (fun _ => Metric.isOpen_ball.measurableSet) hdisj _ hlog (by
      intro i p hp
      apply positiveKernel_lower_of_distance_le p (2 * r) (by positivity)
      change dist p.1 p.2 ≤ 2 * r
      have h₁ := Metric.mem_ball.mp hp.1
      have h₂ := Metric.mem_ball.mp hp.2
      calc
        _ ≤ dist p.1 (c i) + dist (c i) p.2 := dist_triangle _ _ _
        _ ≤ r + r := add_le_add h₁.le (by simpa only [dist_comm] using h₂.le)
        _ = _ := by ring)
  have hp := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos
  have hn := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (negativeEnergy_le μ hm2)
  have hm : 0 ≤ ∫ z : ℂ, ‖z‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [EReal.coe_ennreal_ofReal, max_eq_left hsum] at hp
  rw [EReal.coe_ennreal_ofReal, max_eq_left hm] at hn
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub hp hn

end LogEnergyPilot.Theorem12
