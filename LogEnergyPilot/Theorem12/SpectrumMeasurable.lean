import LogEnergyPilot.Theorem12.SpectrumEncoding

/-! Measurable enumeration of complex matrix spectra, including algebraic multiplicities. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

instance complexMatrixMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℂ))

instance complexMatrixBorelSpace (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))

/-- A canonical complete enumeration of the characteristic roots. -/
def matrixSpectrum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : BorelSortedSpectrum n :=
  (exists_sorted_complex_spectrum M.charpoly.roots n (by
    simpa only [Fintype.card_fin] using card_roots_charpoly M)).choose

lemma matrixSpectrum_roots (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (List.ofFn (matrixSpectrum n M).val : Multiset ℂ) = M.charpoly.roots :=
  (exists_sorted_complex_spectrum M.charpoly.roots n (by
    simpa only [Fintype.card_fin] using card_roots_charpoly M)).choose_spec

lemma charpoly_eq_prod_matrixSpectrum (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly = ∏ i, (X - C ((matrixSpectrum n M).val i)) := by
  rw [Polynomial.eq_prod_roots_of_monic_of_splits_id (Matrix.charpoly_monic M)
    (IsAlgClosed.splits _), ← matrixSpectrum_roots]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn, Function.comp_apply]

lemma measurable_matrixSpectrum {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (A : Ω → Matrix (Fin n) (Fin n) ℂ) (hA : Measurable A) :
    Measurable (fun ω => matrixSpectrum n (A ω)) := by
  apply (measurableEmbedding_complexSpectrumEncoding n).measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro m
  have heq : (fun ω => complexSpectrumEncoding n (matrixSpectrum n (A ω)) m) =
      (fun ω => (Matrix.scalar (Fin n) (m : ℂ) - A ω).det) := by
    funext ω
    rw [← Matrix.eval_charpoly, charpoly_eq_prod_matrixSpectrum]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, complexSpectrumEncoding]
  change Measurable (fun ω => complexSpectrumEncoding n (matrixSpectrum n (A ω)) m)
  rw [heq]
  have hd : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
    continuous_id.matrix_det
  apply hd.measurable.comp
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have hc : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact measurable_const.sub (hc.comp hA)

lemma measurable_matrixSpectrum_coordinate {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (A : Ω → Matrix (Fin n) (Fin n) ℂ) (hA : Measurable A) (k : Fin n) :
    Measurable (fun ω => (matrixSpectrum n (A ω)).val k) :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_matrixSpectrum n A hA))

lemma measurable_complex_normalizedMatrix {Ω : Type*} [MeasurableSpace Ω]
    (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2)) :
    Measurable (normalizedMatrix A n ε) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (hA (i, j)).div_const _

lemma empiricalMeasure_eq_spectrum {Ω : Type*} (A : MatrixFamily Ω)
    (n : ℕ+) (ε : NoiseScale) (ω : Ω) :
    empiricalMeasure A n ε ω = (n : ℝ≥0∞)⁻¹ •
      ∑ k : Fin (n : ℕ), Measure.dirac ((matrixSpectrum n (normalizedMatrix A n ε ω)).val k) := by
  rw [empiricalMeasure, ← matrixSpectrum_roots]
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn, Function.comp_apply]

lemma empiricalMeasure_apply_spectrum {Ω : Type*} (A : MatrixFamily Ω)
    (n : ℕ+) (ε : NoiseScale) (ω : Ω) (B : Set ℂ) (hB : MeasurableSet B) :
    empiricalMeasure A n ε ω B = (n : ℝ≥0∞)⁻¹ *
      ∑ k : Fin (n : ℕ), B.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
        ((matrixSpectrum n (normalizedMatrix A n ε ω)).val k) := by
  rw [empiricalMeasure_eq_spectrum, Measure.smul_apply, Measure.finset_sum_apply]
  simp only [Measure.dirac_apply' _ hB, smul_eq_mul]
  rfl

lemma measurable_empiricalMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (A : MatrixFamily Ω) (n : ℕ+) (ε : NoiseScale)
    (hA : ∀ ij : Fin (n : ℕ) × Fin (n : ℕ), Measurable (fun ω => A n ε ω ij.1 ij.2))
    (B : Set ℂ) (hB : MeasurableSet B) :
    Measurable (fun ω => empiricalMeasure A n ε ω B) := by
  simp_rw [empiricalMeasure_apply_spectrum A n ε _ B hB]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact (measurable_const.indicator hB).comp
    (measurable_matrixSpectrum_coordinate n (normalizedMatrix A n ε)
      (measurable_complex_normalizedMatrix A n ε hA) k)

end LogEnergyPilot.Theorem12
