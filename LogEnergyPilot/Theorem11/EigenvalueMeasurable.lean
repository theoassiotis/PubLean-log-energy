import LogEnergyPilot.Theorem11.MatrixMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Matrix

/-! Measurability of ordered spectra via an injective continuous Vieta encoding.
No continuity or measurable choice of eigenvectors is assumed. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem11

/-- Decreasing finite real tuples. -/
abbrev SortedSpectrum (n : ℕ) := {v : Fin n → ℝ // Antitone v}

/-- Values of the monic root polynomial at the natural numbers. -/
def spectrumEncoding (n : ℕ) (v : SortedSpectrum n) : ℕ → ℝ :=
  fun m => ∏ i, ((m : ℝ) - v.val i)

lemma continuous_spectrumEncoding (n : ℕ) : Continuous (spectrumEncoding n) := by
  unfold spectrumEncoding
  apply continuous_pi
  intro m
  exact continuous_finset_prod _ (fun i _ =>
    continuous_const.sub ((continuous_apply i).comp continuous_subtype_val))

lemma roots_prod_ofFn (n : ℕ) (v : Fin n → ℝ) :
    (∏ i, (X - C (v i))).roots = (List.ofFn v : Multiset ℝ) := by
  simpa only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] using
    Polynomial.roots_multiset_prod_X_sub_C (List.ofFn v : Multiset ℝ)

lemma sort_ofFn_sortedSpectrum (n : ℕ) (v : SortedSpectrum n) :
    (List.ofFn v.val : Multiset ℝ).sort (· ≥ ·) = List.ofFn v.val := by
  rw [Multiset.coe_sort, List.mergeSort_of_sorted]
  simpa [List.Sorted] using v.property.ofFn_sorted

lemma spectrumEncoding_injective (n : ℕ) : Function.Injective (spectrumEncoding n) := by
  intro v w h
  let p : ℝ[X] := ∏ i, (X - C (v.val i))
  let q : ℝ[X] := ∏ i, (X - C (w.val i))
  have hinf : Set.Infinite (Set.range (fun m : ℕ => (m : ℝ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q (hinf.mono (by
    rintro _ ⟨m, rfl⟩
    have hm := congrFun h m
    simpa only [p, q, spectrumEncoding, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using hm))
  have hroots : (List.ofFn v.val : Multiset ℝ) = (List.ofFn w.val : Multiset ℝ) := by
    rw [← roots_prod_ofFn, ← roots_prod_ofFn]
    exact congrArg Polynomial.roots hpq
  have hsort := congrArg (fun s : Multiset ℝ => s.sort (· ≥ ·)) hroots
  change (List.ofFn v.val : Multiset ℝ).sort (· ≥ ·) =
    (List.ofFn w.val : Multiset ℝ).sort (· ≥ ·) at hsort
  rw [sort_ofFn_sortedSpectrum, sort_ofFn_sortedSpectrum] at hsort
  exact Subtype.ext (List.ofFn_inj.mp hsort)

lemma measurableEmbedding_spectrumEncoding (n : ℕ) :
    MeasurableEmbedding (spectrumEncoding n) := by
  letI : PolishSpace (SortedSpectrum n) :=
    (isClosed_antitone (α := ℝ) (β := Fin n)).polishSpace
  exact (continuous_spectrumEncoding n).measurableEmbedding (spectrumEncoding_injective n)

lemma charpoly_eq_prod_eigenvalues_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin (Fintype.card ι), (X - C (hA.eigenvalues₀ i)) := by
  rw [hA.charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues]
  let e : ι ≃ Fin (Fintype.card ι) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  exact Equiv.prod_comp e (fun j => (X - C (hA.eigenvalues₀ j)))

lemma measurable_sorted_eigenvalues {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (hHerm : ∀ ω, (A ω).IsHermitian) :
    Measurable (fun ω => (⟨(hHerm ω).eigenvalues₀, (hHerm ω).eigenvalues₀_antitone⟩ :
      SortedSpectrum (Fintype.card (Fin n)))) := by
  let E : Ω → SortedSpectrum (Fintype.card (Fin n)) :=
    fun ω => ⟨(hHerm ω).eigenvalues₀, (hHerm ω).eigenvalues₀_antitone⟩
  change Measurable E
  apply (measurableEmbedding_spectrumEncoding _).measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro m
  have heq : (fun ω => spectrumEncoding _ (E ω) m) =
      (fun ω => (Matrix.scalar (Fin n) (m : ℝ) - A ω).det) := by
    funext ω
    rw [← Matrix.eval_charpoly, charpoly_eq_prod_eigenvalues_zero (hHerm ω)]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, spectrumEncoding, E]
  change Measurable (fun ω => spectrumEncoding _ (E ω) m)
  rw [heq]
  have hd : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    continuous_id.matrix_det
  apply hd.measurable.comp
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have hc : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) := by
    change Measurable (fun M : Fin n → Fin n → ℝ => M i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact measurable_const.sub (hc.comp hA)

lemma measurable_matrix_eigenvalue {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (hHerm : ∀ ω, (A ω).IsHermitian) (k : Fin n) :
    Measurable (fun ω => (hHerm ω).eigenvalues k) := by
  have hs := measurable_sorted_eigenvalues n A hA hHerm
  have hval := measurable_subtype_coe.comp hs
  exact (measurable_pi_apply _).comp hval

/-- All ordered eigenvalue variables in the model are measurable. -/
lemma measurable_eigenvalue {Ω : Type*} [MeasurableSpace Ω]
    (W : UpperIndex → Ω → ℝ) (hW : ∀ u, Measurable (W u))
    (n : ℕ+) (k : Fin (n : ℕ)) : Measurable (eigenvalue W n k) :=
  measurable_matrix_eigenvalue (n : ℕ) (normalizedMatrix W n)
    (measurable_normalizedMatrix W hW n) (normalizedMatrix_isHermitian W n) k

end LogEnergyPilot.Theorem11
