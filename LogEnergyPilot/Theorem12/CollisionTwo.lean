import LogEnergyPilot.Theorem12.MeanEnergyUpper

/-! The dimension-two collision upper bound, equation (12). -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

lemma collisionProbability_le_atom_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hfinite : ∃ K : Set ℂ, K.Finite ∧ μ Kᶜ = 0) (B : ℝ≥0∞)
    (hb : ∀ z : ℂ, μ {z} ≤ B) : collisionProbability μ ≤ B := by
  obtain ⟨K, hK, hsupport⟩ := hfinite
  have hsum : (∑ z ∈ hK.toFinset, μ {z}) = 1 := by
    rw [sum_measure_singleton]
    simpa only [hK.coe_toFinset] using (prob_compl_eq_zero_iff hK.measurableSet).mp hsupport
  rw [collisionProbability_eq_sum μ K hK hsupport]
  calc
    _ ≤ ∑ z ∈ hK.toFinset, B * μ {z} := Finset.sum_le_sum (fun z _ => by
      rw [pow_two]; exact mul_le_mul_right' (hb z) _)
    _ = B := by rw [← Finset.mul_sum, hsum, mul_one]

def commonArray (n : ℕ+) : (Fin (n : ℕ) × Fin (n : ℕ)) → ℝ := fun _ => -1 / Real.sqrt 255

lemma bernoulli_common_atom_mass :
    bernoulliMeasure {(-1 / Real.sqrt 255 : ℝ)} = ENNReal.ofReal commonMass := by
  have hne : (Real.sqrt 255 : ℝ) ≠ -1 / Real.sqrt 255 := by
    have hpos : 0 < Real.sqrt 255 := Real.sqrt_pos.mpr (by norm_num)
    have hneg : -1 / Real.sqrt 255 < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    exact ne_of_gt (hneg.trans hpos)
  simp [bernoulliMeasure, Measure.dirac_apply', hne]


lemma bernoulli_common_array_mass (n : ℕ+) :
    (Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure)) {commonArray n} =
      ENNReal.ofReal commonMass ^ ((n : ℕ) ^ 2) := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [commonArray, bernoulli_common_atom_mass, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, pow_two]

lemma common_two_charpoly :
    (zeroNoiseMatrix 2 (commonArray 2)).charpoly =
      X * (X - C (2 * ((-1 / Real.sqrt 255 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ))) := by
  let t : ℂ := ((-1 / Real.sqrt 255 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)
  have hM : zeroNoiseMatrix 2 (commonArray 2) = (fun _ _ : Fin 2 => t) := by
    ext i j
    rfl
  rw [hM, show 2 * ((-1 / Real.sqrt 255 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) = 2 * t by dsimp [t]; ring]
  rw [Matrix.charpoly_fin_two]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two]
  rw [sub_self, map_zero, add_zero, show 2 * t = t + t by ring, map_add]
  ring

lemma common_two_empirical_atom_le (z : ℂ) :
    matrixEmpiricalMeasure 2 (zeroNoiseMatrix 2 (commonArray 2)) {z} ≤ (1 / 2 : ℝ≥0∞) := by
  let a : ℂ := 2 * ((-1 / Real.sqrt 255 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hroots : (zeroNoiseMatrix 2 (commonArray 2)).charpoly.roots = {0, a} := by
    rw [common_two_charpoly, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X,
      Polynomial.roots_X_sub_C]
    rfl
  by_cases hz : z = 0
  · subst z
    simp [matrixEmpiricalMeasure, hroots, Measure.dirac_apply', ha]
  · by_cases hza : z = a
    · subst z
      simp [matrixEmpiricalMeasure, hroots, Measure.dirac_apply', Ne.symm ha]
    · simp [matrixEmpiricalMeasure, hroots, Measure.dirac_apply', Ne.symm hz, Ne.symm hza]

theorem zeroNoise_two_atom_bound (z : ℂ) :
    zeroNoiseSpectralMeasure 2 {z} ≤ ENNReal.ofReal (1 - commonMass ^ 4 / 2) := by
  let Q := Measure.pi (fun _ : Fin 2 × Fin 2 => bernoulliMeasure)
  let E : Set ((Fin 2 × Fin 2) → ℝ) := {commonArray 2}
  have hE : MeasurableSet E := measurableSet_singleton _
  have hmass : Q E = ENNReal.ofReal commonMass ^ 4 := bernoulli_common_array_mass 2
  rw [zeroNoiseSpectralMeasure, matrixSpectralLaw_apply _ _ {z} (measurableSet_singleton z),
    lintegral_map (measurable_matrixEmpiricalMeasure_apply _ {z} (measurableSet_singleton z))
      (measurable_zeroNoiseMatrix 2)]
  calc
    _ ≤ ∫⁻ x, E.indicator (fun _ => (1 / 2 : ℝ≥0∞)) x + Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂Q := by
      apply lintegral_mono
      intro x
      change matrixEmpiricalMeasure 2 (zeroNoiseMatrix 2 x) {z} ≤
        E.indicator (fun _ => (1 / 2 : ℝ≥0∞)) x + Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x
      by_cases hx : x ∈ E
      · have heq : x = commonArray 2 := hx
        rw [indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx), add_zero, heq]
        exact common_two_empirical_atom_le z
      · rw [indicator_of_notMem hx, indicator_of_mem hx, zero_add]
        letI : IsProbabilityMeasure (matrixEmpiricalMeasure 2 (zeroNoiseMatrix 2 x)) := by
          constructor
          rw [matrixEmpiricalMeasure, Measure.smul_apply, smul_eq_mul,
            sum_dirac_multiset_univ, card_roots_charpoly]
          norm_num
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        exact prob_le_one
    _ = (1 / 2 : ℝ≥0∞) * Q E + Q Eᶜ := by
      rw [lintegral_add_left' (measurable_const.indicator hE).aemeasurable,
        lintegral_indicator_const hE, lintegral_indicator_const hE.compl, one_mul]
    _ = ENNReal.ofReal (1 - commonMass ^ 4 / 2) := by
      rw [prob_compl_eq_one_sub hE, hmass]
      norm_num [commonMass, ENNReal.ofReal, Real.toNNReal_div]
      have hrat : ((1 / 2 : ℝ≥0) * (255 / 256) ^ 4 + (1 - (255 / 256) ^ 4)) = 4361683967 / 8589934592 := by
        have hle : (255 / 256 : ℝ≥0) ^ 4 ≤ 1 := by
          exact_mod_cast (show (255 / 256 : ℝ) ^ 4 ≤ 1 by norm_num)
        apply NNReal.coe_injective
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hle]
        norm_num
      have h := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hrat
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_sub,
        ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (256 : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (8589934592 : ℝ≥0) ≠ 0),
        ENNReal.coe_ofNat, ENNReal.coe_one, one_div, ENNReal.coe_inv_two] using h

/-- The actual zero-noise mean law has collision coefficient at most 65/128. -/
theorem collision_zeroNoise_two_upper :
    (collisionProbability (zeroNoiseSpectralMeasure 2)).toReal ≤ (65 / 128 : ℝ) := by
  have h := collisionProbability_le_atom_bound (zeroNoiseSpectralMeasure 2)
    (zeroNoiseSpectralMeasure_finite_support 2) _ zeroNoise_two_atom_bound
  exact (ENNReal.toReal_le_of_le_ofReal (by norm_num [commonMass]) h).trans collision_two_upper_constant

end LogEnergyPilot.Theorem12
