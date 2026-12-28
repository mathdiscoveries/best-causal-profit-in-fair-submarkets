/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Shape
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample values of the curve

Four values of the curve with certified digits (`sample_values`). Each value uses one parameter `β`,
equal to the logarithm of a rational number or to twice such a logarithm, at which the values of
`sinh` and `cosh` in `ψ_c` and its derivative are rational. The tangent of `ψ_c` at `β` bounds the
infimum from below, and the quotient at `β` bounds it from above. The logarithms are bounded by
partial sums of the series of `artanh` and a bound for the remainder.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

theorem sinh_nat_mul_log {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.sinh ((k : ℝ) * Real.log s) = (s ^ k - (s ^ k)⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs]

theorem cosh_nat_mul_log {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.cosh ((k : ℝ) * Real.log s) = (s ^ k + (s ^ k)⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs]

theorem log_ratio_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1) ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤ 2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1) +
        x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  have h2 := Real.sum_range_le_log_div h0 h1 n
  have h3 := Real.log_div_le_sum_range_add h0 h1 n
  constructor <;> linarith

/-- Certified bounds for the curve from one parameter. -/
theorem curve_mem_of_tangent {c R β lo hi : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hβ : 0 < β)
    (h1 : lo ≤ psiSlope c β) (h2 : β * psiSlope c β ≤ R * Real.log 2 + psi c β)
    (h3 : R * Real.log 2 + psi c β < hi * β) : curve c R ∈ Set.Ico lo hi := by
  refine ⟨h1.trans (le_curve fun y hy => ?_), (curve_le hc hR hβ).trans_lt ?_⟩
  · rw [le_div_iff₀ hy]
    linarith [psi_tangent hc hβ hy]
  · rwa [div_lt_iff₀ hβ]

theorem log_s_free : (2613061/2500000 : ℝ) < Real.log (310/109) ∧
    Real.log (310/109) < (104522443/100000000 : ℝ) := by
  have e : Real.log (310/109 : ℝ) = 1 * Real.log 2 + Real.log (155/109 : ℝ) := by
    rw [show (310/109 : ℝ) = 2 ^ 1 * (155/109) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 23/132) (by norm_num) (by norm_num) 6
  rw [show ((1 + 23/132) / (1 - 23/132) : ℝ) = 155/109 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

theorem log_b_free : (46864319/100000000 : ℝ) < Real.log (107981/67580) ∧
    Real.log (107981/67580) < (23432161/50000000 : ℝ) := by
  have e : Real.log (107981/67580 : ℝ) = 1 * Real.log 2 - Real.log (135160/107981 : ℝ) := by
    rw [show (107981/67580 : ℝ) = 2 ^ 1 / (135160/107981) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 27179/243141) (by norm_num) (by norm_num) 5
  rw [show ((1 + 27179/243141) / (1 - 27179/243141) : ℝ) = 135160/107981 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

/-- The value `W_c(1/2)` at `c = 0`, from the parameter `β = 1 log (310/109)`. -/
theorem curve_free : curve (0) (1/2) ∈ Set.Ico (0.77994 : ℝ) 0.77995 := by
  obtain ⟨u0, v0⟩ := log_s_free
  obtain ⟨u1, v1⟩ := log_b_free
  have hβ : 0 < 1 * Real.log (310/109) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hb : baseDepth (0) = 1 := by
    have hf : ⌊2 * (0 : ℝ)⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [baseDepth, hf]
  have e1 : logRatio (0) 1 (1 * Real.log (310/109)) = 0 := by
    rw [logRatio, show 1 * Real.log (310/109) * ((1 : ℕ) - 2 * (0) : ℝ) = ((1 : ℕ) : ℝ) * Real.log (310/109) by
      push_cast; ring, show 1 * Real.log (310/109) = ((1 : ℕ) : ℝ) * Real.log (310/109) by push_cast; ring,
      sinh_nat_mul_log (by norm_num)]
    rw [← Real.log_one]
    congr 1
    norm_num
  have e2 : logRatio (0) (1 + 1) (1 * Real.log (310/109)) = Real.log (107981/67580) := by
    rw [logRatio, show 1 * Real.log (310/109) * ((1 + 1 : ℕ) - 2 * (0) : ℝ) = ((1 + 1 : ℕ) : ℝ) * Real.log (310/109) by
      push_cast; ring, show 1 * Real.log (310/109) = ((1 : ℕ) : ℝ) * Real.log (310/109) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num)]
    congr 1
    norm_num
  have hN := logRatio_base_nonpos (c := 0) (by norm_num) hβ
  rw [hb] at hN
  have hM : maxDepth (0) (1 * Real.log (310/109)) = 1 :=
    maxDepth_eq (by norm_num) hβ hb.le hN
      (by rw [e2]; exact Real.log_pos (by norm_num))
  have s1 : ratioSlope (1) (1 * Real.log (310/109)) = 0 := by
    rw [ratioSlope, show 1 * Real.log (310/109) * (1) = ((1 : ℕ) : ℝ) * Real.log (310/109) by
      push_cast; ring, show 1 * Real.log (310/109) = ((1 : ℕ) : ℝ) * Real.log (310/109) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have s2 : ratioSlope (2) (1 * Real.log (310/109)) = 84219/107981 := by
    rw [ratioSlope, show 1 * Real.log (310/109) * (2) = ((2 : ℕ) : ℝ) * Real.log (310/109) by
      push_cast; ring, show 1 * Real.log (310/109) = ((1 : ℕ) : ℝ) * Real.log (310/109) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have hs : psiSlope (0) (1 * Real.log (310/109)) = 84219/107981 := by
    rw [psiSlope, hM, psiPieceSlope,
      show (((1 + 1 : ℕ) : ℝ) - 2 * (0)) = 2 by norm_num,
      show (((1 : ℕ) : ℝ) - 2 * (0)) = 1 by norm_num, s1, s2]
    norm_num
  have hp : psi (0) (1 * Real.log (310/109)) = Real.log (107981/67580) / 1 - 0 / 2 := by
    rw [psi, hM, e1, e2]
    norm_num
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  refine curve_mem_of_tangent (by norm_num) (by norm_num) hβ ?_ ?_ ?_
  · rw [hs]; norm_num
  · rw [hs, hp]
    norm_num
    linarith
  · rw [hp]
    norm_num
    linarith

theorem log_s_quarter : (81700397/100000000 : ℝ) < Real.log (867/383) ∧
    Real.log (867/383) < (204251/250000 : ℝ) := by
  have e : Real.log (867/383 : ℝ) = 1 * Real.log 2 + Real.log (867/766 : ℝ) := by
    rw [show (867/383 : ℝ) = 2 ^ 1 * (867/766) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 101/1633) (by norm_num) (by norm_num) 4
  rw [show ((1 + 101/1633) / (1 - 101/1633) : ℝ) = 867/766 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

theorem log_a_quarter : (99527221/100000000 : ℝ) < Real.log (898378/332061) ∧
    Real.log (898378/332061) < (12440903/12500000 : ℝ) := by
  have e : Real.log (898378/332061 : ℝ) = 1 * Real.log 2 + Real.log (449189/332061 : ℝ) := by
    rw [show (898378/332061 : ℝ) = 2 ^ 1 * (449189/332061) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 58564/390625) (by norm_num) (by norm_num) 6
  rw [show ((1 + 58564/390625) / (1 - 58564/390625) : ℝ) = 449189/332061 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

theorem log_b_quarter : (15522349/100000000 : ℝ) < Real.log (696818523163/596632594116) ∧
    Real.log (696818523163/596632594116) < (970147/6250000 : ℝ) := by
  have e : Real.log (696818523163/596632594116 : ℝ) = 0 * Real.log 2 + Real.log (696818523163/596632594116 : ℝ) := by
    rw [show (696818523163/596632594116 : ℝ) = 2 ^ 0 * (696818523163/596632594116) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 100185929047/1293451117279) (by norm_num) (by norm_num) 4
  rw [show ((1 + 100185929047/1293451117279) / (1 - 100185929047/1293451117279) : ℝ) = 696818523163/596632594116 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

/-- The value `W_c(1/2)` at `c = 1/4`, from the parameter `β = 2 log (867/383)`. -/
theorem curve_quarter : curve (1/4) (1/2) ∈ Set.Ico (0.61164 : ℝ) 0.61165 := by
  obtain ⟨u0, v0⟩ := log_s_quarter
  obtain ⟨u1, v1⟩ := log_a_quarter
  obtain ⟨u2, v2⟩ := log_b_quarter
  have hβ : 0 < 2 * Real.log (867/383) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hb : baseDepth (1/4) = 1 := by
    have hf : ⌊2 * (1/4 : ℝ)⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [baseDepth, hf]
  have e1 : logRatio (1/4) 1 (2 * Real.log (867/383)) = -Real.log (898378/332061) := by
    rw [logRatio, show 2 * Real.log (867/383) * ((1 : ℕ) - 2 * (1/4) : ℝ) = ((1 : ℕ) : ℝ) * Real.log (867/383) by
      push_cast; ring, show 2 * Real.log (867/383) = ((2 : ℕ) : ℝ) * Real.log (867/383) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num)]
    rw [← Real.log_inv]
    congr 1
    norm_num
  have e2 : logRatio (1/4) (1 + 1) (2 * Real.log (867/383)) = Real.log (696818523163/596632594116) := by
    rw [logRatio, show 2 * Real.log (867/383) * ((1 + 1 : ℕ) - 2 * (1/4) : ℝ) = ((3 : ℕ) : ℝ) * Real.log (867/383) by
      push_cast; ring, show 2 * Real.log (867/383) = ((1 + 1 : ℕ) : ℝ) * Real.log (867/383) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num)]
    congr 1
    norm_num
  have hN := logRatio_base_nonpos (c := 1/4) (by norm_num) hβ
  rw [hb] at hN
  have hM : maxDepth (1/4) (2 * Real.log (867/383)) = 1 :=
    maxDepth_eq (by norm_num) hβ hb.le hN
      (by rw [e2]; exact Real.log_pos (by norm_num))
  have s1 : ratioSlope (1/2) (2 * Real.log (867/383)) = -151250/449189 := by
    rw [ratioSlope, show 2 * Real.log (867/383) * (1/2) = ((1 : ℕ) : ℝ) * Real.log (867/383) by
      push_cast; ring, show 2 * Real.log (867/383) = ((2 : ℕ) : ℝ) * Real.log (867/383) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have s2 : ratioSlope (3/2) (2 * Real.log (867/383)) = 138748815214006250/313003215601064807 := by
    rw [ratioSlope, show 2 * Real.log (867/383) * (3/2) = ((3 : ℕ) : ℝ) * Real.log (867/383) by
      push_cast; ring, show 2 * Real.log (867/383) = ((2 : ℕ) : ℝ) * Real.log (867/383) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have hs : psiSlope (1/4) (2 * Real.log (867/383)) = 191445716028208125/313003215601064807 := by
    rw [psiSlope, hM, psiPieceSlope,
      show (((1 + 1 : ℕ) : ℝ) - 2 * (1/4)) = 3/2 by norm_num,
      show (((1 : ℕ) : ℝ) - 2 * (1/4)) = 1/2 by norm_num, s1, s2]
    norm_num
  have hp : psi (1/4) (2 * Real.log (867/383)) = Real.log (696818523163/596632594116) / 1 - -Real.log (898378/332061) / 2 := by
    rw [psi, hM, e1, e2]
    norm_num
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  refine curve_mem_of_tangent (by norm_num) (by norm_num) hβ ?_ ?_ ?_
  · rw [hs]; norm_num
  · rw [hs, hp]
    norm_num
    linarith
  · rw [hp]
    norm_num
    linarith

theorem log_s_half : (31257217/20000000 : ℝ) < Real.log (797/167) ∧
    Real.log (797/167) < (19535761/12500000 : ℝ) := by
  have e : Real.log (797/167 : ℝ) = 2 * Real.log 2 + Real.log (797/668 : ℝ) := by
    rw [show (797/167 : ℝ) = 2 ^ 2 * (797/668) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 129/1465) (by norm_num) (by norm_num) 4
  rw [show ((1 + 129/1465) / (1 - 129/1465) : ℝ) = 797/668 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

theorem log_b_half : (792527/1562500 : ℝ) < Real.log (663098/399297) ∧
    Real.log (663098/399297) < (50721731/100000000 : ℝ) := by
  have e : Real.log (663098/399297 : ℝ) = 1 * Real.log 2 - Real.log (399297/331549 : ℝ) := by
    rw [show (663098/399297 : ℝ) = 2 ^ 1 / (399297/331549) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 33874/365423) (by norm_num) (by norm_num) 5
  rw [show ((1 + 33874/365423) / (1 - 33874/365423) : ℝ) = 399297/331549 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

/-- The value `W_c(1/3)` at `c = 1/2`, from the parameter `β = 1 log (797/167)`. -/
theorem curve_half_third : curve (1/2) (1/3) ∈ Set.Ico (0.45794 : ℝ) 0.45795 := by
  obtain ⟨u0, v0⟩ := log_s_half
  obtain ⟨u1, v1⟩ := log_b_half
  have hβ : 0 < 1 * Real.log (797/167) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hb : baseDepth (1/2) = 2 := by
    have hf : ⌊2 * (1/2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [baseDepth, hf]
  have e1 : logRatio (1/2) 2 (1 * Real.log (797/167)) = -Real.log (2) := by
    rw [logRatio, show 1 * Real.log (797/167) * ((2 : ℕ) - 2 * (1/2) : ℝ) = ((1 : ℕ) : ℝ) * Real.log (797/167) by
      push_cast; ring, show 1 * Real.log (797/167) = ((1 : ℕ) : ℝ) * Real.log (797/167) by push_cast; ring,
      sinh_nat_mul_log (by norm_num)]
    rw [← Real.log_inv]
    congr 1
    norm_num
  have e2 : logRatio (1/2) (2 + 1) (1 * Real.log (797/167)) = Real.log (663098/399297) := by
    rw [logRatio, show 1 * Real.log (797/167) * ((2 + 1 : ℕ) - 2 * (1/2) : ℝ) = ((2 : ℕ) : ℝ) * Real.log (797/167) by
      push_cast; ring, show 1 * Real.log (797/167) = ((1 : ℕ) : ℝ) * Real.log (797/167) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num)]
    congr 1
    norm_num
  have hN := logRatio_base_nonpos (c := 1/2) (by norm_num) hβ
  rw [hb] at hN
  have hM : maxDepth (1/2) (1 * Real.log (797/167)) = 2 :=
    maxDepth_eq (by norm_num) hβ hb.le hN
      (by rw [e2]; exact Real.log_pos (by norm_num))
  have s1 : ratioSlope (1) (1 * Real.log (797/167)) = 0 := by
    rw [ratioSlope, show 1 * Real.log (797/167) * (1) = ((1 : ℕ) : ℝ) * Real.log (797/167) by
      push_cast; ring, show 1 * Real.log (797/167) = ((1 : ℕ) : ℝ) * Real.log (797/167) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have s2 : ratioSlope (2) (1 * Real.log (797/167)) = 303660/331549 := by
    rw [ratioSlope, show 1 * Real.log (797/167) * (2) = ((2 : ℕ) : ℝ) * Real.log (797/167) by
      push_cast; ring, show 1 * Real.log (797/167) = ((1 : ℕ) : ℝ) * Real.log (797/167) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have hs : psiSlope (1/2) (1 * Real.log (797/167)) = 151830/331549 := by
    rw [psiSlope, hM, psiPieceSlope,
      show (((2 + 1 : ℕ) : ℝ) - 2 * (1/2)) = 2 by norm_num,
      show (((2 : ℕ) : ℝ) - 2 * (1/2)) = 1 by norm_num, s1, s2]
    norm_num
  have hp : psi (1/2) (1 * Real.log (797/167)) = Real.log (663098/399297) / 2 - -Real.log (2) / 3 := by
    rw [psi, hM, e1, e2]
    norm_num
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  refine curve_mem_of_tangent (by norm_num) (by norm_num) hβ ?_ ?_ ?_
  · rw [hs]; norm_num
  · rw [hs, hp]
    norm_num
    linarith
  · rw [hp]
    norm_num
    linarith

theorem log_s_three_quarters : (6897877/5000000 : ℝ) < Real.log (445/112) ∧
    Real.log (445/112) < (137957543/100000000 : ℝ) := by
  have e : Real.log (445/112 : ℝ) = 2 * Real.log 2 - Real.log (448/445 : ℝ) := by
    rw [show (445/112 : ℝ) = 2 ^ 2 / (448/445) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 3/893) (by norm_num) (by norm_num) 2
  rw [show ((1 + 3/893) / (1 - 3/893) : ℝ) = 448/445 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

theorem log_a_three_quarters : (53353567/25000000 : ℝ) < Real.log (210569/24920) ∧
    Real.log (210569/24920) < (213414271/100000000 : ℝ) := by
  have e : Real.log (210569/24920 : ℝ) = 3 * Real.log 2 + Real.log (210569/199360 : ℝ) := by
    rw [show (210569/24920 : ℝ) = 2 ^ 3 * (210569/199360) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 11209/409929) (by norm_num) (by norm_num) 3
  rw [show ((1 + 11209/409929) / (1 - 11209/409929) : ℝ) = 210569/199360 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

theorem log_b_three_quarters : (14236481/50000000 : ℝ) < Real.log (13951759387/10494758960) ∧
    Real.log (13951759387/10494758960) < (5694593/20000000 : ℝ) := by
  have e : Real.log (13951759387/10494758960 : ℝ) = 0 * Real.log 2 + Real.log (13951759387/10494758960 : ℝ) := by
    rw [show (13951759387/10494758960 : ℝ) = 2 ^ 0 * (13951759387/10494758960) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  obtain ⟨h1, h2⟩ := log_ratio_bounds (x := 3457000427/24446518347) (by norm_num) (by norm_num) 5
  rw [show ((1 + 3457000427/24446518347) / (1 - 3457000427/24446518347) : ℝ) = 13951759387/10494758960 by norm_num] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  rw [e]
  constructor <;> linarith

/-- The value `W_c(1/3)` at `c = 3/4`, from the parameter `β = 2 log (445/112)`. -/
theorem curve_three_quarters : curve (3/4) (1/3) ∈ Set.Ico (0.393161 : ℝ) 0.39317 := by
  obtain ⟨u0, v0⟩ := log_s_three_quarters
  obtain ⟨u1, v1⟩ := log_a_three_quarters
  obtain ⟨u2, v2⟩ := log_b_three_quarters
  have hβ : 0 < 2 * Real.log (445/112) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hb : baseDepth (3/4) = 2 := by
    have hf : ⌊2 * (3/4 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [baseDepth, hf]
  have e1 : logRatio (3/4) 2 (2 * Real.log (445/112)) = -Real.log (210569/24920) := by
    rw [logRatio, show 2 * Real.log (445/112) * ((2 : ℕ) - 2 * (3/4) : ℝ) = ((1 : ℕ) : ℝ) * Real.log (445/112) by
      push_cast; ring, show 2 * Real.log (445/112) = ((2 : ℕ) : ℝ) * Real.log (445/112) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num)]
    rw [← Real.log_inv]
    congr 1
    norm_num
  have e2 : logRatio (3/4) (2 + 1) (2 * Real.log (445/112)) = Real.log (13951759387/10494758960) := by
    rw [logRatio, show 2 * Real.log (445/112) * ((2 + 1 : ℕ) - 2 * (3/4) : ℝ) = ((2 + 1 : ℕ) : ℝ) * Real.log (445/112) by
      push_cast; ring, show 2 * Real.log (445/112) = ((2 : ℕ) : ℝ) * Real.log (445/112) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num)]
    congr 1
    norm_num
  have hN := logRatio_base_nonpos (c := 3/4) (by norm_num) hβ
  rw [hb] at hN
  have hM : maxDepth (3/4) (2 * Real.log (445/112)) = 2 :=
    maxDepth_eq (by norm_num) hβ hb.le hN
      (by rw [e2]; exact Real.log_pos (by norm_num))
  have s1 : ratioSlope (1/2) (2 * Real.log (445/112)) = -185481/421138 := by
    rw [ratioSlope, show 2 * Real.log (445/112) * (1/2) = ((1 : ℕ) : ℝ) * Real.log (445/112) by
      push_cast; ring, show 2 * Real.log (445/112) = ((2 : ℕ) : ℝ) * Real.log (445/112) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have s2 : ratioSlope (3/2) (2 * Real.log (445/112)) = 2894945984402547/5875616044722406 := by
    rw [ratioSlope, show 2 * Real.log (445/112) * (3/2) = ((3 : ℕ) : ℝ) * Real.log (445/112) by
      push_cast; ring, show 2 * Real.log (445/112) = ((2 : ℕ) : ℝ) * Real.log (445/112) by push_cast; ring,
      sinh_nat_mul_log (by norm_num), sinh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num), cosh_nat_mul_log (by norm_num)]
    norm_num
  have hs : psiSlope (3/4) (2 * Real.log (445/112)) = 4620136839642645/11751232089444812 := by
    rw [psiSlope, hM, psiPieceSlope,
      show (((2 + 1 : ℕ) : ℝ) - 2 * (3/4)) = 3/2 by norm_num,
      show (((2 : ℕ) : ℝ) - 2 * (3/4)) = 1/2 by norm_num, s1, s2]
    norm_num
  have hp : psi (3/4) (2 * Real.log (445/112)) = Real.log (13951759387/10494758960) / 2 - -Real.log (210569/24920) / 3 := by
    rw [psi, hM, e1, e2]
    norm_num
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  refine curve_mem_of_tangent (by norm_num) (by norm_num) hβ ?_ ?_ ?_
  · rw [hs]; norm_num
  · rw [hs, hp]
    norm_num
    linarith
  · rw [hp]
    norm_num
    linarith

/-- Four values of the curve, each to five decimal places (rounded down), and the hindsight levels
at the three positive costs. -/
theorem sample_values :
    curve 0 (1 / 2) ∈ Set.Ico (0.77994 : ℝ) 0.77995 ∧
      (curve (1 / 4) (1 / 2) ∈ Set.Ico (0.61164 : ℝ) 0.61165 ∧ hindsightLevel (1 / 4) = 3 / 4) ∧
      (curve (1 / 2) (1 / 3) ∈ Set.Ico (0.45794 : ℝ) 0.45795 ∧ hindsightLevel (1 / 2) = 1 / 2) ∧
      (curve (3 / 4) (1 / 3) ∈ Set.Ico (0.39316 : ℝ) 0.39317 ∧
        hindsightLevel (3 / 4) = 5 / 12) := by
  refine ⟨curve_free, ⟨curve_quarter, ?_⟩, ⟨curve_half_third, ?_⟩,
    ⟨le_trans (by norm_num) curve_three_quarters.1, curve_three_quarters.2⟩, ?_⟩
  · have hf : ⌊2 * (1 / 4 : ℝ)⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [hindsightLevel, baseDepth, hf]; norm_num
  · have hf : ⌊2 * (1 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [hindsightLevel, baseDepth, hf]; norm_num
  · have hf : ⌊2 * (3 / 4 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
    rw [hindsightLevel, baseDepth, hf]; norm_num

end CausalTradingFairSubmarkets
