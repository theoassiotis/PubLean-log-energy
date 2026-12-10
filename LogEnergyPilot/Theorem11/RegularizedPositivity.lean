import LogEnergyPilot.Theorem11.CompactKernels

/-! Positivity of the supporting-tangent regularizations of logarithmic energy. -/

open MeasureTheory Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma clip_distance_le {C : ℝ} (hC : 0 ≤ C) (x y : ℝ) :
    |clip C x - clip C y| ≤ 2 * C := by
  have hx := clip_mem hC x
  have hy := clip_mem hC y
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

lemma integrable_triangle_quot_prod (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (_hεR : ε ≤ 2 * C) :
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
      max (p.2 - |clip C p.1.1 - clip C p.1.2|) 0 / p.2 ^ 2)
      ((μ.prod ν).prod (volume.restrict (Ioc ε (2 * C)))) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      max (p.2 - |clip C p.1.1 - clip C p.1.2|) 0 / p.2 ^ 2) := by
    unfold clip
    fun_prop
  apply (integrable_const (2 * C / ε ^ 2 : ℝ)).mono' hm.aestronglyMeasurable
  have ht : ∀ᵐ p ∂((μ.prod ν).prod (volume.restrict (Ioc ε (2 * C)))),
      p.2 ∈ Ioc ε (2 * C) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with p hp
  have htpos : 0 < p.2 := hε.trans hp.1
  have hnum : 0 ≤ max (p.2 - |clip C p.1.1 - clip C p.1.2|) 0 := le_max_right _ _
  have hnumle : max (p.2 - |clip C p.1.1 - clip C p.1.2|) 0 ≤ 2 * C :=
    max_le (by linarith only [hp.2, abs_nonneg (clip C p.1.1 - clip C p.1.2)])
      (by linarith only [hC])
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum (sq_nonneg _))]
  exact div_le_div₀ (by linarith only [hC]) hnumle (sq_pos_of_pos hε)
    (sq_le_sq₀ hε.le htpos.le |>.mpr hp.1.le)

lemma integral_regularizedLog_clip (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hεR : ε ≤ 2 * C) :
    (∫ p : ℝ × ℝ, regularizedLog ε |clip C p.1 - clip C p.2| ∂(μ.prod ν)) =
      1 - Real.log (2 * C) - (∫ p : ℝ × ℝ, |clip C p.1 - clip C p.2| ∂(μ.prod ν)) / (2 * C) +
        ∫ t in Ioc ε (2 * C),
          (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(μ.prod ν)) / t ^ 2 := by
  have hip := integrable_triangle_quot_prod μ ν hC hε hεR
  have hid : Integrable (fun p : ℝ × ℝ => |clip C p.1 - clip C p.2|) (μ.prod ν) :=
    ((integrable_clip μ hC.le).comp_fst ν |>.sub ((integrable_clip ν hC.le).comp_snd μ)).abs
  have hbase : Integrable (fun p : ℝ × ℝ => 1 - Real.log (2 * C) -
      |clip C p.1 - clip C p.2| / (2 * C)) (μ.prod ν) :=
    (integrable_const _).sub (hid.div_const _)
  simp_rw [regularizedLog_triangle_formula hε hεR (abs_nonneg _) (clip_distance_le hC.le _ _),
    intervalIntegral.integral_of_le hεR]
  rw [integral_add hbase hip.integral_prod_left, integral_sub (integrable_const _) (hid.div_const _),
    integral_const, integral_div, integral_integral_swap hip]
  simp only [measureReal_univ_eq_one, one_smul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  exact integral_div _ _

lemma integrable_triangle_integral_quot (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hεR : ε ≤ 2 * C) :
    Integrable (fun t => (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(μ.prod ν)) /
      t ^ 2) (volume.restrict (Ioc ε (2 * C))) := by
  have h := (integrable_triangle_quot_prod μ ν hC hε hεR).integral_prod_right
  simp_rw [integral_div] at h
  exact h

lemma regularized_energy_nonneg (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hεR : ε ≤ 2 * C) :
    0 ≤ (∫ p : ℝ × ℝ, regularizedLog ε |clip C p.1 - clip C p.2| ∂(μ.prod μ)) +
        (∫ p : ℝ × ℝ, regularizedLog ε |clip C p.1 - clip C p.2| ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, regularizedLog ε |clip C p.1 - clip C p.2| ∂(μ.prod ν)) := by
  rw [integral_regularizedLog_clip μ μ hC hε hεR, integral_regularizedLog_clip ν ν hC hε hεR,
    integral_regularizedLog_clip μ ν hC hε hεR]
  have hi₁ := integrable_triangle_integral_quot μ μ hC hε hεR
  have hi₂ := integrable_triangle_integral_quot ν ν hC hε hεR
  have hi₃ := integrable_triangle_integral_quot μ ν hC hε hεR
  have hnon : 0 ≤ (∫ t in Ioc ε (2 * C),
      ((∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(μ.prod μ)) +
       (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(ν.prod ν)) -
       2 * (∫ p : ℝ × ℝ, max (t - |clip C p.1 - clip C p.2|) 0 ∂(μ.prod ν))) / t ^ 2) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (triangular_energy_nonneg μ ν hC.le (hε.trans ht.1).le) (sq_nonneg _)
  simp_rw [sub_div, add_div, mul_div_assoc] at hnon
  have heq := integral_sub (hi₁.add hi₂) (hi₃.const_mul 2)
  dsimp only [Pi.add_apply] at heq
  rw [heq, integral_add hi₁ hi₂, integral_const_mul] at hnon
  have hd := distance_energy_nonpos μ ν hC.le
  have hden : 0 < 2 * C := by linarith only [hC]
  have hd' := div_nonpos_of_nonpos_of_nonneg hd hden.le
  simp only [sub_div, add_div, mul_div_assoc] at hd'
  linarith only [hnon, hd']

end LogEnergyPilot.Theorem11
