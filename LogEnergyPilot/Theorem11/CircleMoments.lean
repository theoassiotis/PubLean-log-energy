import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Circle moments used to compute the semicircle logarithmic potential. -/

open MeasureTheory Complex Real Metric Set
open scoped Topology
noncomputable section
namespace LogEnergyPilot.Theorem11

lemma circleAverage_nat_pow (n : ℕ) : circleAverage (fun z : ℂ => z ^ n) 0 1 = (0 : ℂ) ^ n := by
  apply circleAverage_of_differentiable_on
  intro z _
  fun_prop

lemma circleIntegrable_zpow (n : ℤ) : CircleIntegrable (fun z : ℂ => z ^ n) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  apply continuousOn_id.zpow₀
  intro z hz
  simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hz
  exact Or.inl (by intro h; change z = 0 at h; rw [h, norm_zero] at hz; norm_num at hz)

lemma circleAverage_zpow (n : ℤ) :
    circleAverage (fun z : ℂ => z ^ n) 0 1 = if n = 0 then 1 else 0 := by
  cases n with
  | ofNat n =>
    change circleAverage (fun z : ℂ => z ^ (n : ℤ)) 0 1 = if (n : ℤ) = 0 then 1 else 0
    simp only [zpow_natCast]
    rw [circleAverage_nat_pow]
    by_cases hn : n = 0
    · subst n; norm_num
    · have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
      simp only [hz, if_false]
      exact zero_pow hn
  | negSucc n =>
    have heq := circleAverage_zero_one_congr_inv (f := fun z : ℂ => z ^ (n + 1))
    simpa only [zpow_negSucc, ← inv_pow, circleAverage_nat_pow, zero_pow (Nat.succ_ne_zero n),
      Int.negSucc_ne_zero, if_false] using heq

lemma circle_weight_laurent (z : ℂ) (hz : ‖z‖ = 1) :
    (z.im : ℂ) ^ 2 = (2 - z ^ 2 - z ^ (-2 : ℤ)) / 4 := by
  rw [zpow_neg, zpow_ofNat, ← inv_pow, Complex.inv_eq_conj hz]
  have hs : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h
    nlinarith only [h]
  apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith only [hs]

lemma circleAverage_weighted_pow_laurent (n : ℕ) : circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * z ^ n) 0 1 =
    circleAverage (fun z : ℂ => (2 * z ^ (n : ℤ) - z ^ ((n : ℤ) + 2) -
      z ^ ((n : ℤ) - 2)) / 4) 0 1 := by
  apply circleAverage_congr_sphere
  intro z hz
  simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hz
  have hne : z ≠ 0 := by intro h; simp only [h, norm_zero] at hz; norm_num at hz
  dsimp only
  have hp : z ^ ((n : ℤ) + 2) = z ^ n * z ^ (2 : ℤ) := by
    rw [zpow_add₀ hne, zpow_natCast]
  have hm : z ^ ((n : ℤ) - 2) = z ^ n * z ^ (-2 : ℤ) := by
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_natCast]
  rw [circle_weight_laurent z hz, hp, hm, zpow_natCast, zpow_ofNat]
  ring

lemma circleAverage_weighted_pow (n : ℕ) :
    circleAverage (fun z : ℂ => (z.im : ℂ) ^ 2 * z ^ n) 0 1 =
      if n = 0 then (1 / 2 : ℂ) else if n = 2 then -(1 / 4 : ℂ) else 0 := by
  rw [circleAverage_weighted_pow_laurent]
  have hi₁ := (circleIntegrable_zpow (n : ℤ)).const_mul (2 : ℂ)
  have hi₂ := circleIntegrable_zpow ((n : ℤ) + 2)
  have hi₃ := circleIntegrable_zpow ((n : ℤ) - 2)
  have hsub : CircleIntegrable (fun z : ℂ => 2 * z ^ (n : ℤ) - z ^ ((n : ℤ) + 2)) 0 1 :=
    hi₁.sub hi₂
  have hs₁ := circleAverage_sub
    (f₁ := fun z : ℂ => 2 * z ^ (n : ℤ) - z ^ ((n : ℤ) + 2))
    (f₂ := fun z : ℂ => z ^ ((n : ℤ) - 2)) hsub hi₃
  have hs₂ := circleAverage_sub (f₁ := fun z : ℂ => 2 * z ^ (n : ℤ))
    (f₂ := fun z : ℂ => z ^ ((n : ℤ) + 2)) hi₁ hi₂
  simp only [Pi.sub_def] at hs₁ hs₂
  have hdiv : ∀ f : ℂ → ℂ, circleAverage (fun z => f z / 4) 0 1 = circleAverage f 0 1 / 4 := by
    intro f
    have h : circleAverage (fun z => (4 : ℂ)⁻¹ * f z) 0 1 =
        (4 : ℂ)⁻¹ * circleAverage f 0 1 :=
      circleAverage_fun_smul (𝕜 := ℂ) (a := (4 : ℂ)⁻¹) (f := f)
    simpa only [div_eq_mul_inv, mul_comm] using h
  rw [hdiv, hs₁, hs₂]
  have htwo : circleAverage (fun z : ℂ => 2 * z ^ (n : ℤ)) 0 1 =
      2 * circleAverage (fun z : ℂ => z ^ (n : ℤ)) 0 1 :=
      circleAverage_fun_smul (𝕜 := ℂ) (a := (2 : ℂ))
  rw [htwo, circleAverage_zpow, circleAverage_zpow, circleAverage_zpow]
  by_cases h0 : n = 0
  · subst n; norm_num
  · by_cases h2 : n = 2
    · subst n; norm_num
    · have h0' : (n : ℤ) ≠ 0 := by exact_mod_cast h0
      have hp : (n : ℤ) + 2 ≠ 0 := by omega
      have hm : (n : ℤ) - 2 ≠ 0 := by omega
      simp only [h0, h2, h0', hp, hm, if_false, mul_zero, sub_self, zero_div]

end LogEnergyPilot.Theorem11
