/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Shape
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The curve `W_c` for little information

This file proves Part C4 (`curve_small_information`), as at the end of Section 9 of
the written proof. With `R log 2 = t ^ 6 / 2` the leading term is `t ^ 3`, and the error is at most a constant times
`t ^ 5`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace CausalTradingFairSubmarkets

/-- The two-sided estimate of `W_c(R)` in the variable `t`. The three ranges of the parameter are
`v ≤ 2 t`, `2 t < v ≤ t₁` and `t₁ < v`. -/
theorem curve_small_bound {c : ℝ} (hc : 0 ≤ c) :
    ∃ C t₂ : ℝ, 0 < C ∧ 0 < t₂ ∧ ∀ t R : ℝ, 0 < t → t ≤ t₂ → 0 ≤ R →
      R * Real.log 2 = t ^ 6 / 2 → |curve c R - t ^ 3| ≤ C * t ^ 5 := by
  obtain ⟨K, t₀, hK, ht₀, ht₀1, h⟩ := psi_small hc
  set t₁ : ℝ := min t₀ (1 / (4 * K + 1)) with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  have ht₁1 : t₁ ≤ 1 := (min_le_left _ _).trans ht₀1
  have hKt : K * t₁ ^ 2 ≤ 1 / 4 := by
    have h1 : t₁ * (4 * K + 1) ≤ 1 := by
      have := min_le_right t₀ (1 / (4 * K + 1))
      rwa [← ht₁, le_div_iff₀ (by positivity)] at this
    have h2 : t₁ ^ 2 ≤ t₁ := by nlinarith
    nlinarith
  have hs : 0 < psi c (t₁ ^ 3) / t₁ ^ 3 := div_pos (psi_pos c _ hc (by positivity)) (by positivity)
  set s : ℝ := psi c (t₁ ^ 3) / t₁ ^ 3 with hsd
  refine ⟨32 * K, min (t₁ / 2) (min 1 s), by positivity, by positivity,
    fun t R ht htt hR hRt => ?_⟩
  have g1 : 2 * t ≤ t₁ := by linarith [htt.trans (min_le_left _ _)]
  have g2 : t ≤ 1 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g3 : t ≤ s := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  have g4 : t ^ 3 ≤ s := (pow_le_of_le_one ht.le g2 (by norm_num)).trans g3
  have ht3 : 0 < t ^ 3 := by positivity
  have ht5 : 0 < t ^ 5 := by positivity
  have hKt5 : 0 < K * t ^ 5 := by positivity
  rw [abs_le]
  constructor
  · suffices t ^ 3 - 32 * K * t ^ 5 ≤ curve c R by linarith
    refine le_curve fun β hβ => ?_
    obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 < v ∧ v ^ 3 = β :=
      ⟨β ^ ((1 : ℝ) / 3), by positivity, by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num⟩
    rw [hRt]
    have hv3 : 0 < v ^ 3 := by positivity
    rcases le_total v t₁ with hvt | hvt
    · have h1 := (abs_le.1 (h v hv (hvt.trans (min_le_left _ _)))).1
      rcases le_total v (2 * t) with h2 | h2
      · rw [le_div_iff₀ hv3]
        have h3 : v ^ 5 ≤ 32 * t ^ 5 := by
          calc v ^ 5 ≤ (2 * t) ^ 5 := pow_le_pow_left₀ hv.le h2 5
            _ = _ := by ring
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hK hv3).le
        have h5 := sq_nonneg (t ^ 3 - v ^ 3)
        have e1 : K * v ^ 8 = K * v ^ 3 * v ^ 5 := by ring
        have e2 : (t ^ 3 - v ^ 3) ^ 2 = t ^ 6 - 2 * (t ^ 3 * v ^ 3) + (v ^ 3) ^ 2 := by ring
        have e3 : (t ^ 3 - 32 * K * t ^ 5) * v ^ 3 = t ^ 3 * v ^ 3 - K * v ^ 3 * (32 * t ^ 5) := by
          ring
        rw [e3]
        linarith
      · have h3 : K * v ^ 2 ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvt 2) hK.le).trans hKt
        have h4 : (2 * t) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
        have e4 : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
        rw [le_div_iff₀ hv3]
        have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (v ^ 3) ^ 2 by positivity)
        have e1 : K * v ^ 8 = K * v ^ 2 * (v ^ 3) ^ 2 := by ring
        have h6 : t ^ 3 * v ^ 3 ≤ v ^ 3 / 8 * v ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) hv3.le
        have h7 : 0 ≤ 32 * K * t ^ 5 * v ^ 3 := by positivity
        have h8 : 0 ≤ t ^ 6 := by positivity
        nlinarith [sq_nonneg (v ^ 3)]
    · have hb : 0 < t₁ ^ 3 := by positivity
      have h1 := psi_tangent hc hb hv3
      have h2 : s ≤ psiSlope c (t₁ ^ 3) := by
        rw [hsd, div_le_iff₀ hb]; linarith [psi_le_mul_slope hc hb]
      have h3 : 0 ≤ v ^ 3 - t₁ ^ 3 := sub_nonneg.2 (pow_le_pow_left₀ ht₁0.le hvt 3)
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      have h5 : psi c (t₁ ^ 3) = s * t₁ ^ 3 := by rw [hsd]; field_simp
      have h6 : s * v ^ 3 ≤ psi c (v ^ 3) := by linarith
      have h7 : s ≤ (t ^ 6 / 2 + psi c (v ^ 3)) / v ^ 3 := by
        rw [le_div_iff₀ hv3]; have : 0 ≤ t ^ 6 := by positivity
        linarith
      linarith
  · have h1 := (abs_le.1 (h t ht (by linarith [min_le_left t₀ (1 / (4 * K + 1))]))).2
    have h2 := curve_le hc hR ht3
    have h3 : (R * Real.log 2 + psi c (t ^ 3)) / t ^ 3 ≤ t ^ 3 + K * t ^ 5 := by
      rw [div_le_iff₀ ht3, hRt]
      have e : (t ^ 3 + K * t ^ 5) * t ^ 3 = (t ^ 3) ^ 2 + K * t ^ 8 := by ring
      have e2 : t ^ 6 = (t ^ 3) ^ 2 := by ring
      rw [e, e2]
      linarith
    linarith

/-- **Part C4.** For every fixed `c ≥ 0`, `W_c(R) = √(2 R log 2) + O(R^{5/6})` as `R → 0+`. The
leading term does not depend on the cost. -/
theorem curve_small_information (c : ℝ) (hc : 0 ≤ c) :
    (fun R : ℝ => curve c R - √(2 * R * Real.log 2)) =O[𝓝[>] 0]
      fun R : ℝ => R ^ ((5 : ℝ) / 6) := by
  obtain ⟨C, t₂, hC, ht₂, h⟩ := curve_small_bound hc
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set κ : ℝ := (2 * Real.log 2) ^ ((1 : ℝ) / 6) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ6 : κ ^ 6 = 2 * Real.log 2 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine IsBigO.of_bound (C * κ ^ 5) ?_
  have h1 : Tendsto (fun R : ℝ => κ * R ^ ((1 : ℝ) / 6)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 ((1 : ℝ) / 6) (Or.inr (by norm_num))).const_mul κ)
    have h2 := this.tendsto
    rw [Real.zero_rpow (by norm_num), mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h1.eventually (ge_mem_nhds ht₂)] with R hR hR2
  have hR0 : 0 < R := hR
  have ht : 0 < κ * R ^ ((1 : ℝ) / 6) := by positivity
  have e6 : (R ^ ((1 : ℝ) / 6)) ^ 6 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
  have e5 : (R ^ ((1 : ℝ) / 6)) ^ 5 = R ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
  have ht6 : (κ * R ^ ((1 : ℝ) / 6)) ^ 6 = 2 * R * Real.log 2 := by
    rw [mul_pow, hκ6, e6]; ring
  have h3 := h _ R ht hR2 hR0.le (by rw [ht6]; ring)
  have e3 : √(2 * R * Real.log 2) = (κ * R ^ ((1 : ℝ) / 6)) ^ 3 := by
    rw [← ht6, show (κ * R ^ ((1 : ℝ) / 6)) ^ 6 = ((κ * R ^ ((1 : ℝ) / 6)) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [e3, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < R ^ ((5 : ℝ) / 6) by positivity)]
  refine h3.trans_eq ?_
  rw [mul_pow, e5]; ring

end CausalTradingFairSubmarkets
