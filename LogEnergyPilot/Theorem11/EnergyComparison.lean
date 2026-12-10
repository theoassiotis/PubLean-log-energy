import LogEnergyPilot.Theorem11.SemicircleEnergy
import LogEnergyPilot.Theorem11.LogPositivity

/-! The energy comparison in equation (8) of the public paper. -/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma mixed_semicircle_potential_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : Set ℝ) (hK : IsCompact K) (hnull : μ Kᶜ = 0) :
    (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod semicircleMeasure)) =
      (1 / 2 : ℝ) - (∫ x : ℝ, x ^ 2 ∂μ) / 4 + (∫ x, effectivePotential x ∂μ) / 2 := by
  let N : ℝ≥0 := ⟨1 / Real.pi, by positivity⟩
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), semicircleDensity x ≤ (N : ℝ≥0∞) := by
    apply Filter.Eventually.of_forall
    intro x
    simpa only [ENNReal.ofReal, Real.toNNReal_of_nonneg
      (show (0 : ℝ) ≤ 1 / Real.pi by positivity)] using semicircleDensity_le x
  have hm2 : Integrable (fun x : ℝ => x ^ 2) μ :=
    integrable_continuous_of_compact μ K hK hnull _ (by fun_prop)
  have hv : Integrable effectivePotential μ := integrable_effectivePotential_of_compact μ K hK hnull
  have hi := integrable_mixed_real_log μ semicircleMeasure semicircleDensity N
    measurable_semicircleDensity.aemeasurable rfl hb hm2 (integrable_semicircle_pow 2)
  rw [integral_prod _ hi]
  simp_rw [semicircle_logarithmic_potential]
  have hbase : Integrable (fun x : ℝ => (1 / 2 : ℝ) - x ^ 2 / 4) μ :=
    (integrable_const _).sub (hm2.div_const 4)
  rw [integral_add hbase (hv.div_const 2),
    integral_sub (integrable_const _) (hm2.div_const 4),
    integral_const, measureReal_univ_eq_one, one_smul]
  simp only [integral_div]

/-- Equation (8), with finite energy obtained from compact support and bounded density.
The proof checks the exact expansion before using nonnegativity of the zero-mass energy. -/
theorem equation_eight (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : Set ℝ)
    (hK : IsCompact K) (hnull : μ Kᶜ = 0) (f : ℝ → ℝ≥0∞) (M : ℝ≥0)
    (hf : AEMeasurable f (volume : Measure ℝ)) (hμ : μ = (volume : Measure ℝ).withDensity f)
    (hbound : ∀ᵐ x ∂(volume : Measure ℝ), f x ≤ (M : ℝ≥0∞)) :
    ∃ e : ℝ, positiveEnergy μ < ⊤ ∧ negativeEnergy μ < ⊤ ∧
      (positiveEnergy μ : EReal) - (negativeEnergy μ : EReal) = (e : EReal) ∧
      (3 / 4 : ℝ) + (∫ x, effectivePotential x ∂μ) ≤ (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂μ) + e := by
  have hm2 : Integrable (fun x : ℝ => x ^ 2) μ :=
    integrable_continuous_of_compact μ K hK hnull _ (by fun_prop)
  have hfinite := finite_logarithmic_energy μ f M hf hμ hbound hm2
  have hp : positiveEnergy μ < ⊤ :=
    hfinite.1.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
  have hn : negativeEnergy μ < ⊤ := hfinite.2.1.trans_lt ENNReal.ofReal_lt_top
  let e : ℝ := ∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod μ)
  refine ⟨e, hp, hn, logEnergy_eq_integral μ hp hn, ?_⟩
  let N : ℝ≥0 := ⟨1 / Real.pi, by positivity⟩
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), semicircleDensity x ≤ (N : ℝ≥0∞) := by
    apply Filter.Eventually.of_forall
    intro x
    simpa only [ENNReal.ofReal, Real.toNNReal_of_nonneg
      (show (0 : ℝ) ≤ 1 / Real.pi by positivity)] using semicircleDensity_le x
  have hquad := log_energy_nonneg_compact_density μ semicircleMeasure K (Icc (-2 : ℝ) 2)
    hK isCompact_Icc hnull semicircle_compact_support f semicircleDensity M N
    hf measurable_semicircleDensity.aemeasurable hμ rfl hbound hb
  have hexcess :
      (1 / 2 : ℝ) * (∫ x, x ^ 2 ∂μ) + e - 3 / 4 =
        (∫ x, effectivePotential x ∂μ) +
          ((∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod μ)) +
           (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(semicircleMeasure.prod semicircleMeasure)) -
           2 * (∫ p : ℝ × ℝ, -Real.log (p.1 - p.2) ∂(μ.prod semicircleMeasure))) := by
    rw [integral_semicircle_log_energy, mixed_semicircle_potential_integral μ K hK hnull]
    dsimp only [e]
    ring
  linarith only [hexcess, hquad]

end LogEnergyPilot.Theorem11
