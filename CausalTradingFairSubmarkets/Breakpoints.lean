/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Depth
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Breakpoints of `M_c(β)`

For `c > 0` and every integer `j ≥ m + 1`, `m = ⌊2c⌋ + 1`, the function `S_j` is strictly increasing
on `(0, ∞)` with exactly one zero `β_j`. The zeros decrease to `0` and are the points where `M_c`
jumps (`maxDepth_breakpoints`). For `c ≥ 0`, `β > 0` and `j ≥ m` the
comparison `j ≤ M_c(β) ↔ S_j(β) ≤ 0` is `le_maxDepth_iff`.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-- Strict convexity of `sinh` through the origin. It gives the monotonicity of `y coth y` that the
written proof quotes in Section 8. -/
theorem mul_sinh_lt_mul_sinh {a b β : ℝ} (ha : 0 < a) (hab : a < b) (hβ : 0 < β) :
    b * Real.sinh (β * a) < a * Real.sinh (β * b) := by
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
    refine strictConvexOn_of_deriv2_pos (convex_Ici 0) Real.continuous_sinh.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    simpa using hx
  have hb : 0 < b := ha.trans hab
  have h := hconv.2 (show β * b ∈ Set.Ici (0 : ℝ) by simp; positivity)
    (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by simp) (by positivity : β * b ≠ 0)
    (div_pos ha hb) (sub_pos.2 ((div_lt_one hb).2 hab)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero] at h
  have h1 : a / b * (β * b) = β * a := by field_simp
  rw [h1, div_mul_eq_mul_div, lt_div_iff₀ hb] at h
  linarith

/-- The derivative of `log (sinh (β a) / sinh β)` in `β`. -/
noncomputable def ratioSlope (a β : ℝ) : ℝ :=
  a * Real.cosh (β * a) / Real.sinh (β * a) - Real.cosh β / Real.sinh β

/-- Positivity of the derivative of `S_j` when `j - 2c > 1`. -/
theorem ratioSlope_pos {a β : ℝ} (ha : 1 < a) (hβ : 0 < β) : 0 < ratioSlope a β := by
  have h1 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have h2 : 0 < Real.sinh (β * a) := Real.sinh_pos_iff.2 (by positivity)
  have h := mul_sinh_lt_mul_sinh (a := a - 1) (b := a + 1) (by linarith) (by linarith) hβ
  have e1 : β * (a + 1) = β * a + β := by ring
  have e2 : β * (a - 1) = β * a - β := by ring
  rw [e1, e2, Real.sinh_add, Real.sinh_sub] at h
  rw [ratioSlope, sub_pos, div_lt_div_iff₀ h1 h2]
  nlinarith

/-- The function `S_j` is differentiable. -/
theorem hasDerivAt_logRatio {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β) :
    HasDerivAt (logRatio c j) (ratioSlope ((j : ℝ) - 2 * c) β) β := by
  have h1 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have ha : 0 < (j : ℝ) - 2 * c := by linarith
  have h2 : 0 < Real.sinh (β * ((j : ℝ) - 2 * c)) := Real.sinh_pos_iff.2 (by positivity)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have d1 : HasDerivAt (fun b : ℝ => Real.sinh (b * ((j : ℝ) - 2 * c)))
      (Real.cosh (β * ((j : ℝ) - 2 * c)) * (1 * ((j : ℝ) - 2 * c))) β :=
    ((hasDerivAt_id β).mul_const _).sinh
  have d2 : HasDerivAt (fun b : ℝ => (j : ℝ) * Real.sinh b) ((j : ℝ) * Real.cosh β) β :=
    (Real.hasDerivAt_sinh β).const_mul _
  have h := (d1.div d2 (mul_pos hj' h1).ne').log (div_pos h2 (mul_pos hj' h1)).ne'
  refine h.congr_deriv ?_
  simp only [ratioSlope, Pi.div_apply]
  field_simp

/-- Sign of `S_j`. -/
theorem logRatio_nonpos_iff {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β) :
    logRatio c j β ≤ 0 ↔ Real.sinh (β * ((j : ℝ) - 2 * c)) ≤ (j : ℝ) * Real.sinh β := by
  have h1 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have ha : 0 < (j : ℝ) - 2 * c := by linarith
  have h2 : 0 < Real.sinh (β * ((j : ℝ) - 2 * c)) := Real.sinh_pos_iff.2 (by positivity)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  rw [logRatio, Real.log_nonpos_iff (by positivity), div_le_one (by positivity)]

/-- Zeros of `S_j`. -/
theorem logRatio_eq_zero_iff {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β) :
    logRatio c j β = 0 ↔ Real.sinh (β * ((j : ℝ) - 2 * c)) = (j : ℝ) * Real.sinh β := by
  have h1 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have ha : 0 < (j : ℝ) - 2 * c := by linarith
  have h2 : 0 < Real.sinh (β * ((j : ℝ) - 2 * c)) := Real.sinh_pos_iff.2 (by positivity)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  constructor
  · intro h
    have h3 := Real.eq_one_of_pos_of_log_eq_zero (by positivity) h
    exact (div_eq_one_iff_eq (by positivity)).1 h3
  · intro h
    rw [logRatio, h, div_self (by positivity), Real.log_one]

/-- One step of the sign pattern of `j ↦ S_j(β)`: this replaces the convexity argument of Lemma 1 of
the written proof. -/
theorem logRatio_succ_pos {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β)
    (h : 0 ≤ logRatio c j β) : 0 < logRatio c (j + 1) β := by
  have h1 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have h3 : (j : ℝ) * Real.sinh β ≤ Real.sinh (β * ((j : ℝ) - 2 * c)) := by
    rcases h.eq_or_lt with h | h
    · exact ((logRatio_eq_zero_iff hj hj0 hβ).1 h.symm).ge
    · by_contra hcon
      exact absurd ((logRatio_nonpos_iff hj hj0 hβ).2 (not_le.1 hcon).le) (not_le.2 h)
  by_contra hcon
  have h4 := (logRatio_nonpos_iff (c := c) (j := j + 1) (by push_cast; linarith)
    (Nat.succ_pos j) hβ).1 (not_lt.1 hcon)
  have e : β * (((j + 1 : ℕ) : ℝ) - 2 * c) = β * ((j : ℝ) - 2 * c) + β := by push_cast; ring
  rw [e, Real.sinh_add] at h4
  have h5 : 1 < Real.cosh β := Real.one_lt_cosh.2 hβ.ne'
  have h6 : 1 ≤ Real.cosh (β * ((j : ℝ) - 2 * c)) := Real.one_le_cosh _
  have h7 : 0 < (j : ℝ) * Real.sinh β := by positivity
  push_cast at h4
  nlinarith

/-- Once `S_j` is nonnegative for some `j > 2c`, all later ones are positive. -/
theorem logRatio_pos_of_lt {c β : ℝ} {j k : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β)
    (h : 0 ≤ logRatio c j β) (hjk : j < k) : 0 < logRatio c k β := by
  induction k, hjk using Nat.le_induction with
  | base => exact logRatio_succ_pos hj hj0 hβ h
  | succ k hk ih =>
    have : (j : ℝ) < k := by exact_mod_cast hk
    exact logRatio_succ_pos (by linarith) (by omega) hβ ih.le

/-- The number `m` is positive. -/
theorem baseDepth_pos (c : ℝ) : 0 < baseDepth c := Nat.succ_pos _

/-- `M_c(β)` in terms of the signs of `S_j`. -/
theorem le_maxDepth_iff {c β : ℝ} {j : ℕ} (hc : 0 ≤ c) (hβ : 0 < β) (hj : baseDepth c ≤ j) :
    j ≤ maxDepth c β ↔ logRatio c j β ≤ 0 := by
  obtain ⟨hG, -, h1, -⟩ := maxDepth_spec c β hc hβ
  have hj0 : 0 < j := (baseDepth_pos c).trans_le hj
  have hjc : 2 * c < j := (lt_baseDepth c).trans_le (by exact_mod_cast hj)
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    rcases h.eq_or_lt with h | h
    · rw [h] at hcon; linarith
    · linarith [logRatio_pos_of_lt hjc hj0 hβ hcon.le h]
  · intro h
    exact hG.2 ((logRatio_nonpos_iff hjc hj0 hβ).1 h)

/-- The function `S_j` is strictly increasing when `j - 2c > 1`. -/
theorem logRatio_strictMonoOn {c : ℝ} {j : ℕ} (hj : 1 < (j : ℝ) - 2 * c) (hj0 : 0 < j) :
    StrictMonoOn (logRatio c j) (Set.Ioi 0) := by
  have hd : ∀ β ∈ Set.Ioi (0 : ℝ), HasDerivAt (logRatio c j) (ratioSlope ((j : ℝ) - 2 * c) β) β :=
    fun β hβ => hasDerivAt_logRatio (by linarith) hj0 hβ
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun β hβ => (hd β hβ).continuousAt.continuousWithinAt) ?_
  intro β hβ
  rw [interior_Ioi] at hβ
  rw [(hd β hβ).deriv]
  exact ratioSlope_pos hj hβ

/-- A point where `S_j` is nonnegative, for `j - 2c > 1` and any `c`. -/
theorem exists_logRatio_nonneg {c : ℝ} {j : ℕ} (hj : 1 < (j : ℝ) - 2 * c) (hj0 : 0 < j) :
    ∃ y : ℝ, 0 < y ∧ 0 ≤ logRatio c j y := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  set a : ℝ := (j : ℝ) - 2 * c with ha
  refine ⟨j / (a - 1), div_pos hj' (by linarith), ?_⟩
  set y : ℝ := j / (a - 1) with hydef
  have hy : 0 < y := div_pos hj' (by linarith)
  have hya : y * (a - 1) = j := by rw [hydef]; field_simp [show a - 1 ≠ 0 by linarith]
  by_contra hcon
  have h := (logRatio_nonpos_iff (by linarith) hj0 hy).1 (not_le.1 hcon).le
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have e : y * ((j : ℝ) - 2 * c) = j + y := by rw [← ha, ← hya]; ring
  have h5 : (j : ℝ) ≤ Real.sinh j := Real.self_le_sinh_iff.2 hj'.le
  have h6 : Real.sinh y < Real.cosh y := Real.sinh_lt_cosh y
  have h7 : 0 < Real.cosh (j : ℝ) := Real.cosh_pos _
  rw [e, Real.sinh_add] at h
  nlinarith

/-- Existence of the root `β_j`. -/
theorem exists_root {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 1 < (j : ℝ) - 2 * c) (hj0 : 0 < j) :
    ∃ β : ℝ, 0 < β ∧ logRatio c j β = 0 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  set a : ℝ := (j : ℝ) - 2 * c with ha
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (logRatio c j) (Set.Ioi 0) := fun β hβ =>
    (hasDerivAt_logRatio (by linarith) hj0 hβ).continuousAt.continuousWithinAt
  -- a point with a nonpositive value
  obtain ⟨x, hx, hx1⟩ : ∃ x : ℝ, 0 < x ∧ logRatio c j x ≤ 0 := by
    have h1 : Tendsto (fun β : ℝ => a * Real.cosh (β * a)) (𝓝 0) (𝓝 (a * Real.cosh (0 * a))) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_mul, Real.cosh_zero, mul_one] at h1
    have h2 := (h1.eventually (gt_mem_nhds (show a < j by linarith))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨x, hx, hx0⟩ := (h2.and self_mem_nhdsWithin).exists
    have hx0 : 0 < x := hx0
    refine ⟨x, hx0, (logRatio_nonpos_iff (by linarith) hj0 hx0).2 ?_⟩
    have h3 : Real.sinh (x * a) ≤ x * a * Real.cosh (x * a) := by
      have h := Real.self_le_sinh_iff.2 (show 0 ≤ x * a by positivity)
      have hmv : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y := by
        intro y hy
        have hmono : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
          intro z hz
          rw [interior_Ici] at hz
          have hz : 0 < z := hz
          have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
              (1 * Real.cosh z + z * Real.sinh z - Real.cosh z) z :=
            ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
          rw [hd.deriv]
          have := Real.sinh_pos_iff.2 hz
          nlinarith
        have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
        simp at this
        linarith
      exact hmv _ (by positivity)
    have h4 : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx0.le
    calc Real.sinh (x * a) ≤ x * a * Real.cosh (x * a) := h3
      _ = x * (a * Real.cosh (x * a)) := by ring
      _ ≤ x * j := by nlinarith
      _ ≤ (j : ℝ) * Real.sinh x := by nlinarith
  obtain ⟨y, hy, hy1⟩ := exists_logRatio_nonneg hj hj0
  have hmem : (0 : ℝ) ∈ Set.uIcc (logRatio c j x) (logRatio c j y) := by
    rw [Set.uIcc_of_le (hx1.trans hy1)]; exact ⟨hx1, hy1⟩
  have hsub : Set.uIcc x y ⊆ Set.Ioi 0 := by
    intro z hz
    exact lt_of_lt_of_le (lt_min hx hy) hz.1
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hcont.mono hsub) hmem
  exact ⟨z, hsub hz, hz0⟩

/-- For `j ≥ m + 1` the argument `j - 2c` exceeds one. -/
theorem one_lt_sub {c : ℝ} {j : ℕ} (hj : baseDepth c + 1 ≤ j) : 1 < (j : ℝ) - 2 * c := by
  have h1 := lt_baseDepth c
  have h2 : ((baseDepth c + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
  push_cast at h2
  linarith

/-- **Part C3.** Let `c > 0` and `m = ⌊2c⌋ + 1`. There are numbers `b j` such that, for every integer
`j ≥ m + 1`, `b j` is the only positive root `β` of `sinh (β (j - 2c)) = j sinh β`. They are
strictly decreasing over `j ≥ m + 1` and tend to `0`. The integer `M_c(β)` is `m` for
`β > b (m + 1)` and `j` for `b (j + 1) < β ≤ b j` with `j ≥ m + 1`, and it takes every integer value
from `m` on. -/
theorem maxDepth_breakpoints (c : ℝ) (hc : 0 < c) :
    ∃ b : ℕ → ℝ,
      (∀ j : ℕ, baseDepth c + 1 ≤ j →
        0 < b j ∧ Real.sinh (b j * ((j : ℝ) - 2 * c)) = (j : ℝ) * Real.sinh (b j) ∧
          ∀ β : ℝ, 0 < β → Real.sinh (β * ((j : ℝ) - 2 * c)) = (j : ℝ) * Real.sinh β →
            β = b j) ∧
      StrictAntiOn b (Set.Ici (baseDepth c + 1)) ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ β : ℝ, b (baseDepth c + 1) < β → maxDepth c β = baseDepth c) ∧
      (∀ j : ℕ, baseDepth c + 1 ≤ j → ∀ β ∈ Set.Ioc (b (j + 1)) (b j), maxDepth c β = j) ∧
      ∀ j : ℕ, baseDepth c ≤ j → ∃ β : ℝ, 0 < β ∧ maxDepth c β = j := by
  have hpos : ∀ j : ℕ, baseDepth c + 1 ≤ j → 0 < j := fun j hj => by omega
  have hlt : ∀ j : ℕ, baseDepth c + 1 ≤ j → 2 * c < j := fun j hj => by
    linarith [one_lt_sub hj]
  have hex : ∀ j : ℕ, baseDepth c + 1 ≤ j → ∃ β : ℝ, 0 < β ∧ logRatio c j β = 0 :=
    fun j hj => exists_root hc (one_lt_sub hj) (hpos j hj)
  choose! b hb using hex
  have hmono : ∀ j, baseDepth c + 1 ≤ j → StrictMonoOn (logRatio c j) (Set.Ioi 0) :=
    fun j hj => logRatio_strictMonoOn (one_lt_sub hj) (hpos j hj)
  have hle : ∀ j, baseDepth c + 1 ≤ j → ∀ β, 0 < β → (logRatio c j β ≤ 0 ↔ β ≤ b j) := by
    intro j hj β hβ
    rw [← (hb j hj).2]
    exact (hmono j hj).le_iff_le hβ (hb j hj).1
  have hsucc : ∀ j, baseDepth c + 1 ≤ j → b (j + 1) < b j := by
    intro j hj
    have h1 := logRatio_succ_pos (hlt j hj) (hpos j hj) (hb j hj).1 (hb j hj).2.ge
    by_contra hcon
    exact absurd ((hle (j + 1) (by omega) _ (hb j hj).1).2 (not_lt.1 hcon)) (not_le.2 h1)
  have hanti : StrictAntiOn b (Set.Ici (baseDepth c + 1)) := by
    intro i hi j _ hij
    induction j, hij using Nat.le_induction with
    | base => exact hsucc i hi
    | succ k hk ih =>
      have hi' : baseDepth c + 1 ≤ i := hi
      exact (hsucc k (by omega)).trans (ih (Set.mem_Ici.2 (by omega)))
  have hdepth : ∀ j, baseDepth c + 1 ≤ j → ∀ β, 0 < β → (j ≤ maxDepth c β ↔ β ≤ b j) :=
    fun j hj β hβ => (le_maxDepth_iff hc.le hβ (by omega)).trans (hle j hj β hβ)
  have hbase : ∀ β, 0 < β → baseDepth c ≤ maxDepth c β := fun β hβ =>
    (maxDepth_spec c β hc.le hβ).2.1
  have hM1 : ∀ β : ℝ, b (baseDepth c + 1) < β → maxDepth c β = baseDepth c := by
    intro β hβ
    have hβ0 := (hb _ le_rfl).1.trans hβ
    have h1 := hbase β hβ0
    have h2 := (hdepth _ le_rfl β hβ0).not.2 (not_le.2 hβ)
    omega
  have hM2 : ∀ j : ℕ, baseDepth c + 1 ≤ j → ∀ β ∈ Set.Ioc (b (j + 1)) (b j),
      maxDepth c β = j := by
    intro j hj β hβ
    have hβ0 := (hb (j + 1) (by omega)).1.trans hβ.1
    have h1 := (hdepth j hj β hβ0).2 hβ.2
    have h2 := (hdepth (j + 1) (by omega) β hβ0).not.2 (not_le.2 hβ.1)
    omega
  refine ⟨b, fun j hj => ⟨(hb j hj).1, ?_, fun β hβ h => ?_⟩, hanti, ?_, hM1, hM2, ?_⟩
  · exact (logRatio_eq_zero_iff (hlt j hj) (hpos j hj) (hb j hj).1).1 (hb j hj).2
  · have h0 := (logRatio_eq_zero_iff (hlt j hj) (hpos j hj) hβ).2 h
    exact (hmono j hj).injOn hβ (hb j hj).1 (h0.trans (hb j hj).2.symm)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max (baseDepth c + 1) (maxDepth c ε + 1), fun j hj => ?_⟩
    have hj1 : baseDepth c + 1 ≤ j := (le_max_left _ _).trans hj
    have hj2 : maxDepth c ε + 1 ≤ j := (le_max_right _ _).trans hj
    have h1 := (hdepth j hj1 ε hε).not.1 (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hb j hj1).1]
    exact not_le.1 h1
  · intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · exact ⟨b (baseDepth c + 1) + 1, by linarith [(hb _ le_rfl).1], hM1 _ (by linarith)⟩
    · exact ⟨b j, (hb j hj).1, hM2 j hj _ ⟨hsucc j hj, le_rfl⟩⟩

end CausalTradingFairSubmarkets
