import LogEnergyPilot.Theorem12.AtomicCollision
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak-product convergence and the atomic collision coefficient in Lemma 2.1. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma closePair_limsup_le {ι : Type*} (L : Filter ι)
    (q : ι → ProbabilityMeasure ℂ) (α : ProbabilityMeasure ℂ)
    (hlim : Tendsto q L (𝓝 α)) (δ : ℝ) :
    L.limsup (fun i => ((q i : Measure ℂ).prod (q i : Measure ℂ)) (closePairSet δ)) ≤
      ((α : Measure ℂ).prod (α : Measure ℂ)) (closePairSet δ) := by
  have hprod : Tendsto (fun i => (q i).prod (q i)) L (𝓝 (α.prod α)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hlim.prodMk_nhds hlim)
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprod (isClosed_closePairSet δ)

/-- For a finite atomic limit, every strictly larger collision coefficient eventually
bounds the close-pair mass at a fixed separating cutoff. -/
theorem eventually_closePair_mass_lt {ι : Type*} (L : Filter ι)
    (q : ι → ProbabilityMeasure ℂ) (α : ProbabilityMeasure ℂ)
    (hlim : Tendsto q L (𝓝 α))
    (hfinite : ∃ K : Set ℂ, K.Finite ∧ (α : Measure ℂ) Kᶜ = 0)
    (b : ℝ) (hb : (collisionProbability (α : Measure ℂ)).toReal < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ᶠ i in L, (((q i : Measure ℂ).prod (q i : Measure ℂ)) (closePairSet δ)).toReal < b := by
  obtain ⟨K, hK, hsupport⟩ := hfinite
  obtain ⟨δ, hδ, hδone, hsep⟩ := finite_support_separating_cutoff K hK
  refine ⟨δ, hδ, hδone, ?_⟩
  have hmass := closePair_limsup_le L q α hlim δ
  rw [closePairSet_measure_eq_collision (α : Measure ℂ) K hsupport δ hδ.le hsep] at hmass
  have hcolfin : collisionProbability (α : Measure ℂ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (collisionProbability_le_one _)
  have hev := eventually_lt_of_limsup_lt
    (hmass.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt hcolfin).mpr hb))
  exact hev.mono (fun _ hi => ENNReal.toReal_lt_of_lt_ofReal hi)

end LogEnergyPilot.Theorem12
