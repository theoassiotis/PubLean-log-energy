import LogEnergyPilot.Theorem12.ZeroNoiseLaw

/-! The zero-noise mean spectral law is supported on a finite union of Bernoulli spectra. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology
noncomputable section
namespace LogEnergyPilot.Theorem12

def bernoulliArraySupport (n : ℕ+) : Set ((Fin (n : ℕ) × Fin (n : ℕ)) → ℝ) :=
  Set.univ.pi (fun _ => {(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255})

lemma finite_bernoulliArraySupport (n : ℕ+) : (bernoulliArraySupport n).Finite :=
  Set.Finite.pi (fun _ => (Set.finite_singleton (Real.sqrt 255)).insert (-1 / Real.sqrt 255))

lemma ae_bernoulli_atom_set :
    ∀ᵐ x ∂bernoulliMeasure, x ∈ ({(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255} : Set ℝ) := by
  rw [ae_iff]
  change bernoulliMeasure ({(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255} : Set ℝ)ᶜ = 0
  have hset : MeasurableSet ({(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255} : Set ℝ)ᶜ :=
    ((Set.finite_singleton (Real.sqrt 255)).insert (-1 / Real.sqrt 255)).measurableSet.compl
  have hc : (-1 / Real.sqrt 255 : ℝ) ∉ ({(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255} : Set ℝ)ᶜ := by simp
  have hr : (Real.sqrt 255) ∉ ({(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255} : Set ℝ)ᶜ := by simp
  simp only [bernoulliMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hset, indicator_of_notMem hc, indicator_of_notMem hr,
    mul_zero, add_zero]


lemma ae_bernoulliArraySupport (n : ℕ+) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure), x ∈ bernoulliArraySupport n := by
  have hcoord (i : Fin (n : ℕ) × Fin (n : ℕ)) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure),
        x i ∈ ({(-1 / Real.sqrt 255 : ℝ), Real.sqrt 255} : Set ℝ) := by
    exact (measurePreserving_eval (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure) i).quasiMeasurePreserving.ae ae_bernoulli_atom_set
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  exact fun i _ => hx i

lemma matrixSpectrum_mem_roots (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (matrixSpectrum n M).val k ∈ M.charpoly.roots := by
  rw [← matrixSpectrum_roots]
  exact List.mem_ofFn.mpr ⟨k, rfl⟩

/-- Finite support of the literal zero-noise law, from the Bernoulli atom set alone. -/
theorem zeroNoiseSpectralMeasure_finite_support (n : ℕ+) :
    ∃ K : Set ℂ, K.Finite ∧ zeroNoiseSpectralMeasure n Kᶜ = 0 := by
  let S := bernoulliArraySupport n
  let K : Set ℂ := ⋃ x ∈ S, ((zeroNoiseMatrix n x).charpoly.roots.toFinset : Set ℂ)
  have hK : K.Finite := (finite_bernoulliArraySupport n).biUnion (fun x _ => Finset.finite_toSet _)
  refine ⟨K, hK, ?_⟩
  rw [zeroNoiseSpectralMeasure, matrixSpectralLaw_apply n _ Kᶜ hK.measurableSet.compl,
    lintegral_map (measurable_matrixEmpiricalMeasure_apply n Kᶜ hK.measurableSet.compl)
      (measurable_zeroNoiseMatrix n)]
  calc
    _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂Measure.pi (fun _ : Fin (n : ℕ) × Fin (n : ℕ) => bernoulliMeasure) := by
      apply lintegral_congr_ae
      filter_upwards [ae_bernoulliArraySupport n] with x hx
      rw [matrixEmpiricalMeasure_apply_spectrum n _ Kᶜ hK.measurableSet.compl]
      have hzero (k : Fin (n : ℕ)) : Kᶜ.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
          ((matrixSpectrum n (zeroNoiseMatrix n x)).val k) = 0 := by
        apply indicator_of_notMem
        apply notMem_compl_iff.mpr
        apply mem_iUnion_of_mem x
        apply mem_iUnion_of_mem hx
        exact Multiset.mem_toFinset.mpr (matrixSpectrum_mem_roots n (zeroNoiseMatrix n x) k)
      simp only [hzero, Finset.sum_const_zero, mul_zero]
    _ = 0 := lintegral_zero

end LogEnergyPilot.Theorem12
