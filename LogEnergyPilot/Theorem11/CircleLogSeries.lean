import LogEnergyPilot.Theorem11.CircleMoments

/-! The weighted logarithmic circle average in the open unit disk. -/

open MeasureTheory Complex Real Metric Set
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma circleAverage_weighted_complex_log {a : ℂ} (ha : ‖a‖ < 1) :
    circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * Complex.log (1 - a * z)) 0 1 = a ^ 2 / 8 := by
  let F : ℕ → ℂ → ℂ := fun n z => (a ^ n / (n : ℂ)) * ((z.im : ℂ) ^ 2 * z ^ n)
  have hF (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have hbound (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖F n z‖ ≤ ‖a‖ ^ n := by
    by_cases hn : n = 0
    · subst n; simp only [F, Nat.cast_zero, div_zero, zero_mul, norm_zero, pow_zero, zero_le_one]
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hi : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq hz
      have hi' : |z.im| ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (|z.im|), abs_nonneg z.im, hi]
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, hz, one_pow, mul_one]
      calc
        _ ≤ (‖a‖ ^ n / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hi' (by positivity)
        _ ≤ ‖a‖ ^ n := by rw [mul_one]; exact div_le_self (by positivity) hn'
  have hs (z : ℂ) (hz : ‖z‖ = 1) : HasSum (fun n => F n z)
      ((z.im : ℂ) ^ 2 * -Complex.log (1 - a * z)) := by
    have h := (Complex.hasSum_taylorSeries_neg_log
      (z := a * z) (by rw [norm_mul, hz, mul_one]; exact ha)).mul_left ((z.im : ℂ) ^ 2)
    convert h using 1
    ext n
    dsimp only [F]
    rw [mul_pow]
    ring
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (a := 0) (b := 2 * Real.pi)
    (F := fun n θ => F n (circleMap 0 1 θ))
    (f := fun θ => ((circleMap 0 1 θ).im : ℂ) ^ 2 * -Complex.log (1 - a * circleMap 0 1 θ))
    (fun n _ => ‖a‖ ^ n)
    (fun n => ((hF n).comp (continuous_circleMap 0 1)).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun θ _ => hbound n _ (by simp only [norm_circleMap_zero, abs_one])))
    (ae_of_all _ (fun _ _ => summable_geometric_of_lt_one (norm_nonneg a) ha))
    intervalIntegrable_const
    (ae_of_all _ (fun θ _ => hs _ (by simp only [norm_circleMap_zero, abs_one])))
  have havg := hint.const_smul ((2 * Real.pi)⁻¹ : ℝ)
  change HasSum (fun n => circleAverage (F n) 0 1)
    (circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * -Complex.log (1 - a * z)) 0 1) at havg
  have hterm (n : ℕ) : circleAverage (F n) 0 1 = if n = 2 then -(a ^ 2 / 8) else 0 := by
    have hlin : circleAverage (F n) 0 1 = (a ^ n / (n : ℂ)) *
        circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * z ^ n) 0 1 :=
      circleAverage_fun_smul (𝕜 := ℂ) (a := a ^ n / (n : ℂ))
        (f := fun z : ℂ => (z.im : ℂ) ^ 2 * z ^ n)
    rw [hlin, circleAverage_weighted_pow]
    by_cases h0 : n = 0
    · subst n; norm_num
    · by_cases h2 : n = 2
      · subst n; norm_num; ring
      · simp only [h0, h2, if_false, mul_zero]
  simp_rw [hterm] at havg
  have hval : circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * -Complex.log (1 - a * z)) 0 1 =
      -(a ^ 2 / 8) := havg.unique (hasSum_ite_eq (2 : ℕ) (-(a ^ 2 / 8)))
  have hneg : circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * -Complex.log (1 - a * z)) 0 1 =
      -circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * Complex.log (1 - a * z)) 0 1 := by
    have h : circleAverage (fun z : ℂ => (-1 : ℂ) *
        ((z.im : ℂ) ^ 2 * Complex.log (1 - a * z))) 0 1 =
        (-1 : ℂ) * circleAverage (fun z : ℂ =>
          (z.im : ℂ) ^ 2 * Complex.log (1 - a * z)) 0 1 :=
      circleAverage_fun_smul (𝕜 := ℂ) (a := (-1 : ℂ))
        (f := fun z : ℂ => (z.im : ℂ) ^ 2 * Complex.log (1 - a * z))
    simpa only [neg_one_mul, mul_neg] using h
  rw [hneg] at hval
  exact neg_injective hval

end LogEnergyPilot.Theorem11
