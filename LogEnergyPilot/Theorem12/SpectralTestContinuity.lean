import LogEnergyPilot.Theorem12.RootTupleRelation

/-! Continuity of symmetric spectral tests, including at repeated eigenvalues. -/

open MeasureTheory Set Polynomial Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Sum of a test function over every characteristic root with its multiplicity. -/
def spectralTestSum (n : ℕ) (φ : ℂ → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, φ ((matrixSpectrum n M).val i)

/-- Bounded matrix/root pairs with matching characteristic polynomials. -/
def boundedRootPairs (n : ℕ) (R : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ)) :=
  (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 ((n : ℝ) ^ 2 * R)) ∩
    {p | rootTupleRelation n p.1 p.2}

lemma isCompact_boundedRootPairs (n : ℕ) (R : ℝ) : IsCompact (boundedRootPairs n R) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right (isClosed_rootTupleRelation n)

lemma continuousOn_spectralTestSum (n : ℕ) (φ : ℂ → ℝ) (hφ : Continuous φ)
    (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (spectralTestSum n φ) (Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) R) := by
  let S := boundedRootPairs n R
  let K := Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) R
  let π : S → K := fun p => ⟨p.val.1, p.property.1.1⟩
  have hπ : Continuous π := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective π := by
    intro M
    have hM : ‖M.val‖ ≤ R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using M.property
    have hv : (matrixSpectrum n M.val).val ∈ Metric.closedBall 0 ((n : ℝ) ^ 2 * R) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using matrixSpectrum_norm_bound n M.val R hR hM
    refine ⟨⟨(M.val, (matrixSpectrum n M.val).val), ?_⟩, rfl⟩
    exact ⟨⟨M.property, hv⟩, rootTupleRelation_matrixSpectrum n M.val⟩
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_boundedRootPairs n R)
  have hquot : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hsurj
  apply continuousOn_iff_continuous_restrict.mpr
  apply hquot.continuous_iff.mpr
  have heq : (K.restrict (spectralTestSum n φ)) ∘ π = fun p : S => ∑ i, φ (p.val.2 i) := by
    funext p
    exact (rootTupleRelation_sum p.property.2 φ).symm
  rw [heq]
  apply continuous_finset_sum
  intro i _
  exact hφ.comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

/-- Unordered characteristic-root averages are continuous even when roots coalesce. -/
theorem continuous_spectralTestSum (n : ℕ) (φ : ℂ → ℝ) (hφ : Continuous φ) :
    Continuous (spectralTestSum n φ) := by
  apply continuous_iff_continuousAt.mpr
  intro M
  have hR : 0 ≤ ‖M‖ + 1 := by positivity
  apply (continuousOn_spectralTestSum n φ hφ (‖M‖ + 1) hR).continuousAt
  apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
  simp only [Metric.mem_ball, dist_zero_right]
  linarith only [norm_nonneg M]

end LogEnergyPilot.Theorem12
