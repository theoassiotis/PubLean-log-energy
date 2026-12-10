import LogEnergyPilot.Theorem12.CommonThreeMass
import LogEnergyPilot.Theorem12.DiskEnergyLower

/-! The lower logarithmic-scale estimate from the two all-common spectral clusters. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma closedBalls_zero_disjoint (a : ℂ) (r : ℝ) (hsep : 2 * r < ‖a‖) :
    Disjoint (Metric.closedBall (0 : ℂ) r) (Metric.closedBall a r) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hw' : ‖z - a‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have ht := norm_sub_le z (z - a)
  rw [show z - (z - a) = a by ring] at ht
  linarith only [hz', hw', ht, hsep]

theorem meanSpectral_freeEnergy_lower_at_radius {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (G : Ω → ℂ) (A : MatrixFamily Ω)
    (hX : Measurable X) (hG : Measurable G) (hind : IndepFun X G P)
    (hlX : Measure.map X P = bernoulliMeasure) (hlG : Measure.map G P = gaussianMeasure)
    (ε : NoiseScale)
    (hA : ∀ ij : Fin 3 × Fin 3, Measurable (fun ω => A 3 ε ω ij.1 ij.2))
    (hiA : iIndepFun (fun ij : Fin 3 × Fin 3 => fun ω => A 3 ε ω ij.1 ij.2) P)
    (hlA : ∀ ij : Fin 3 × Fin 3, Measure.map (fun ω => A 3 ε ω ij.1 ij.2) P =
      Measure.map (regularizedEntry X G ε) P)
    (ν : Measure ℂ)
    (hν : ∀ B : Set ℂ, MeasurableSet B → ν B = ∫⁻ ω, empiricalMeasure A 3 ε ω B ∂P)
    (e : ℝ) (he : (positiveEnergy ν : EReal) - (negativeEnergy ν : EReal) = (e : EReal))
    (R : ℝ) (hR : 0 ≤ R) (hε : ε.val ≤ 1)
    (hsmall : 8 * (clusterRadiusConstant R * ε.val) < ‖commonTripleEigenvalue‖)
    (hrsmall : clusterRadiusConstant R * ε.val < 1 / 2) :
    (5 / 9 : ℝ) * commonMass ^ 18 * (ginibreTruncatedMass R).toReal ^ 2 *
      Real.log (1 / (2 * (clusterRadiusConstant R * ε.val))) ≤
      (∫ z : ℂ, ‖z‖ ^ 2 ∂ν) + e := by
  let r := clusterRadiusConstant R * ε.val
  have hr : 0 < r := mul_pos (clusterRadiusConstant_pos R hR) ε.property
  letI := meanMeasure_isProbabilityMeasure P A 3 ε ν hν
  have hm2 := (meanMeasure_moments_of_entry_laws P X G A hX hG hind hlX hlG 3 ε hA hlA ν hν).1
  have hνeq := meanMeasure_eq_extended_at_scale P X G A hX hG hind hlX hlG 3 ε hA hiA hlA ν hν
  obtain ⟨h₀, h₁⟩ := canonical_three_cluster_mass_lower ε R hR hε hsmall
  rw [← hνeq] at h₀ h₁
  have hb₀ := ENNReal.toReal_mono (measure_ne_top ν (Metric.closedBall 0 r)) h₀
  have hb₁ := ENNReal.toReal_mono (measure_ne_top ν (Metric.closedBall (commonTripleCenter ε) r)) h₁
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_ofReal commonMass_pos.le] at hb₀ hb₁
  norm_num only [ENNReal.toReal_ofNat, ENNReal.toReal_one] at hb₀ hb₁
  have hsep : 2 * r < ‖commonTripleCenter ε‖ := by
    have hc := commonTripleCenter_norm_lower ε hε
    dsimp only [r]
    linarith only [hsmall, hc, hr]
  have hd := closedBalls_zero_disjoint (commonTripleCenter ε) r hsep
  let c : Fin 2 → ℂ := ![0, commonTripleCenter ε]
  have hdisj : Pairwise (fun i j => Disjoint (Metric.closedBall (c i) r) (Metric.closedBall (c j) r)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hij rfl)
  have hlower := real_energy_disjoint_disks_lower ν hm2 e he c r hr hrsmall hdisj
  simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one] at hlower
  have hlog : 0 ≤ Real.log (1 / (2 * r)) := Real.log_nonneg
    ((le_div_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith only [hrsmall]))
  have hw₀ : 0 ≤ (2 / 3 : ℝ) * commonMass ^ 9 * (ginibreTruncatedMass R).toReal := by
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg commonMass_pos.le _)) ENNReal.toReal_nonneg
  have hw₁ : 0 ≤ (1 / 3 : ℝ) * commonMass ^ 9 * (ginibreTruncatedMass R).toReal := by
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg commonMass_pos.le _)) ENNReal.toReal_nonneg
  have hs₀ := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ hw₀ ENNReal.toReal_nonneg).mpr hb₀) hlog
  have hs₁ := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ hw₁ ENNReal.toReal_nonneg).mpr hb₁) hlog
  dsimp only [r] at hlower hs₀ hs₁
  nlinarith only [hlower, hs₀, hs₁]

end LogEnergyPilot.Theorem12
