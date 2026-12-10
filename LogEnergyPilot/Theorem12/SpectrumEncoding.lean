import LogEnergyPilot.Theorem12.Empirical
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Multiset.Sort

/-! A Borel ordering and injective polynomial encoding of finite complex spectra.
The auxiliary order does not change the empirical measure or discard multiplicities. -/

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace LogEnergyPilot.Theorem12

/-- Canonical tuples ordered by a measurable embedding of ℂ into ℝ. -/
abbrev BorelSortedSpectrum (n : ℕ) :=
  {v : Fin n → ℂ // Monotone (fun i => embeddingReal ℂ (v i))}

lemma measurableSet_sorted_complex (n : ℕ) :
    MeasurableSet {v : Fin n → ℂ | Monotone (fun i => embeddingReal ℂ (v i))} := by
  simp only [Monotone, setOf_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => measurableSet_le
      ((measurable_embeddingReal ℂ).comp (measurable_pi_apply i))
      ((measurable_embeddingReal ℂ).comp (measurable_pi_apply j)))))

/-- Values of the monic root polynomial at the natural numbers. -/
def complexSpectrumEncoding (n : ℕ) (v : BorelSortedSpectrum n) : ℕ → ℂ :=
  fun m => ∏ i, ((m : ℂ) - v.val i)

lemma continuous_complexSpectrumEncoding (n : ℕ) : Continuous (complexSpectrumEncoding n) := by
  unfold complexSpectrumEncoding
  apply continuous_pi
  intro m
  exact continuous_finset_prod _ (fun i _ =>
    continuous_const.sub ((continuous_apply i).comp continuous_subtype_val))

lemma complex_roots_prod_ofFn (n : ℕ) (v : Fin n → ℂ) :
    (∏ i, (X - C (v i))).roots = (List.ofFn v : Multiset ℂ) := by
  simpa only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] using
    Polynomial.roots_multiset_prod_X_sub_C (List.ofFn v : Multiset ℂ)

lemma sort_ofFn_complex_codes (n : ℕ) (v : BorelSortedSpectrum n) :
    ((List.ofFn v.val : Multiset ℂ).map (embeddingReal ℂ)).sort (· ≤ ·) =
      List.ofFn (fun i => embeddingReal ℂ (v.val i)) := by
  rw [Multiset.map_coe, List.map_ofFn]
  change (List.ofFn (fun i => embeddingReal ℂ (v.val i)) : Multiset ℝ).sort (· ≤ ·) = _
  rw [Multiset.coe_sort, List.mergeSort_of_sorted]
  simpa only [List.Sorted, decide_eq_true_eq] using v.property.ofFn_sorted

lemma complexSpectrumEncoding_injective (n : ℕ) :
    Function.Injective (complexSpectrumEncoding n) := by
  intro v w h
  let p : ℂ[X] := ∏ i, (X - C (v.val i))
  let q : ℂ[X] := ∏ i, (X - C (w.val i))
  have hinf : Set.Infinite (Set.range (fun m : ℕ => (m : ℂ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q (hinf.mono (by
    rintro _ ⟨m, rfl⟩
    have hm := congrFun h m
    simpa only [p, q, complexSpectrumEncoding, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using hm))
  have hroots : (List.ofFn v.val : Multiset ℂ) = (List.ofFn w.val : Multiset ℂ) := by
    rw [← complex_roots_prod_ofFn, ← complex_roots_prod_ofFn]
    exact congrArg Polynomial.roots hpq
  have hsort := congrArg (fun s : Multiset ℂ => (s.map (embeddingReal ℂ)).sort (· ≤ ·)) hroots
  change ((List.ofFn v.val : Multiset ℂ).map (embeddingReal ℂ)).sort (· ≤ ·) =
    ((List.ofFn w.val : Multiset ℂ).map (embeddingReal ℂ)).sort (· ≤ ·) at hsort
  rw [sort_ofFn_complex_codes, sort_ofFn_complex_codes] at hsort
  have hc := List.ofFn_inj.mp hsort
  apply Subtype.ext
  funext i
  exact (measurableEmbedding_embeddingReal ℂ).injective (congrFun hc i)

lemma measurableEmbedding_complexSpectrumEncoding (n : ℕ) :
    MeasurableEmbedding (complexSpectrumEncoding n) := by
  letI : StandardBorelSpace (BorelSortedSpectrum n) := (measurableSet_sorted_complex n).standardBorel
  exact (continuous_complexSpectrumEncoding n).measurable.measurableEmbedding
    (complexSpectrumEncoding_injective n)

lemma exists_sorted_complex_spectrum (s : Multiset ℂ) (n : ℕ) (hs : s.card = n) :
    ∃ v : BorelSortedSpectrum n, (List.ofFn v.val : Multiset ℂ) = s := by
  letI : LinearOrder ℂ := LinearOrder.lift' (embeddingReal ℂ)
    (measurableEmbedding_embeddingReal ℂ).injective
  subst n
  rw [← Multiset.length_sort (r := (· ≤ ·)) (s := s)]
  let l := s.sort (· ≤ ·)
  have hl : List.ofFn l.get = l := List.ofFn_get l
  have hsort : Monotone l.get := List.sorted_le_ofFn_iff.mp (by
    rw [hl]
    exact Multiset.sort_sorted _ _)
  refine ⟨⟨l.get, hsort⟩, ?_⟩
  rw [hl]
  exact Multiset.sort_eq _ _

end LogEnergyPilot.Theorem12
