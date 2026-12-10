import LogEnergyPilot.Theorem12.CommonThreePerturbation

/-! Averaging the two clusters over the independent Bernoulli and Ginibre events. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

def ginibreTruncatedMass (R : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin 3 × Fin 3 => gaussianMeasure)) {g | ‖g‖ ≤ R}

lemma ginibreTruncatedMass_le_one (R : ℝ) : ginibreTruncatedMass R ≤ 1 := prob_le_one

lemma ginibreTruncatedMass_tendsto_one :
    Tendsto (fun n : ℕ => ginibreTruncatedMass (n : ℝ)) atTop (𝓝 1) := by
  let S : ℕ → Set ((Fin 3 × Fin 3) → ℂ) := fun n => {g | ‖g‖ ≤ (n : ℝ)}
  have hm : Monotone S := by
    intro i j hij g hg
    change ‖g‖ ≤ (j : ℝ)
    exact le_trans hg (Nat.cast_le.mpr hij)
  have hu : (⋃ n, S n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨n, hn⟩ := exists_nat_gt ‖g‖
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have h := tendsto_measure_iUnion_atTop (μ := Measure.pi (fun _ : Fin 3 × Fin 3 => gaussianMeasure)) hm
  simpa only [Function.comp_apply, hu, measure_univ, ginibreTruncatedMass, S] using h

lemma ginibreTruncatedMass_toReal_tendsto_one :
    Tendsto (fun n : ℕ => (ginibreTruncatedMass (n : ℝ)).toReal) atTop (𝓝 1) := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).comp ginibreTruncatedMass_tendsto_one

theorem canonical_three_cluster_mass_lower (ε : NoiseScale) (R : ℝ) (hR : 0 ≤ R)
    (hε : ε.val ≤ 1)
    (hsmall : 8 * (clusterRadiusConstant R * ε.val) < ‖commonTripleEigenvalue‖) :
    (2 / 3 : ℝ≥0∞) * ENNReal.ofReal commonMass ^ 9 * ginibreTruncatedMass R ≤
      extendedMeanSpectralMeasure 3 ε.val (Metric.closedBall 0 (clusterRadiusConstant R * ε.val)) ∧
    (1 / 3 : ℝ≥0∞) * ENNReal.ofReal commonMass ^ 9 * ginibreTruncatedMass R ≤
      extendedMeanSpectralMeasure 3 ε.val
        (Metric.closedBall (commonTripleCenter ε) (clusterRadiusConstant R * ε.val)) := by
  let E : Set (((Fin 3 × Fin 3) → ℝ) × ((Fin 3 × Fin 3) → ℂ)) :=
    {commonArray 3} ×ˢ {g | ‖g‖ ≤ R}
  have hE : MeasurableSet E := (measurableSet_singleton _).prod
    (measurableSet_le measurable_norm measurable_const)
  have hmass : canonicalArrayMeasure 3 E = ENNReal.ofReal commonMass ^ 9 * ginibreTruncatedMass R := by
    rw [canonicalArrayMeasure, Measure.prod_prod, bernoulli_common_array_mass]
    norm_num only [PNat.val_ofNat, Nat.reducePow]
    rfl
  have hlower (B : Set ℂ) (hB : MeasurableSet B) (k : ℝ≥0∞)
      (hk : ∀ g : (Fin 3 × Fin 3) → ℂ, ‖g‖ ≤ R → k ≤ matrixEmpiricalMeasure 3 (commonThreeMatrix ε g) B) :
      k * ENNReal.ofReal commonMass ^ 9 * ginibreTruncatedMass R ≤ extendedMeanSpectralMeasure 3 ε.val B := by
    rw [extendedMeanSpectralMeasure, extendedCanonicalMatrix_at_scale,
      matrixSpectralLaw_apply _ _ B hB,
      lintegral_map (measurable_matrixEmpiricalMeasure_apply _ B hB)
        (measurable_canonicalNormalizedMatrix _ ε)]
    calc
      _ = ∫⁻ p, E.indicator (fun _ => k) p ∂canonicalArrayMeasure 3 := by
        calc
          _ = k * canonicalArrayMeasure 3 E := by rw [hmass]; ac_rfl
          _ = _ := (lintegral_indicator_const hE k).symm
      _ ≤ _ := by
        apply lintegral_mono
        intro p
        change E.indicator (fun _ => k) p ≤ matrixEmpiricalMeasure 3 (canonicalNormalizedMatrix 3 ε p) B
        by_cases hp : p ∈ E
        · rw [indicator_of_mem hp]
          have hx : p.1 = commonArray 3 := hp.1
          rcases p with ⟨x, g⟩
          dsimp only at hx
          subst x
          exact hk g hp.2
        · rw [indicator_of_notMem hp]
          exact zero_le _
  constructor
  · apply hlower _ Metric.isClosed_closedBall.measurableSet
    intro g hg
    exact (canonical_common_three_cluster_masses ε R hR g hg hε hsmall).1.ge
  · apply hlower _ Metric.isClosed_closedBall.measurableSet
    intro g hg
    exact (canonical_common_three_cluster_masses ε R hR g hg hε hsmall).2.ge

end LogEnergyPilot.Theorem12
