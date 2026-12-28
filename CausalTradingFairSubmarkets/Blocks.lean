/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Playing block by block

For a cost `c ≥ 0` the profit in one stock is superadditive in the position path, because the
trading cost is subadditive. So a trader who plays separate strategies in separate blocks earns at
least the sum of the block profits. This is the remark on joining pieces in Sections 3 and 7 of the
written proof.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

theorem held_sum {T : ℕ} {J : Type} (s : Finset J) (g : J → Fin T → ℝ) (t : ℕ) :
    held (fun r => ∑ j ∈ s, g j r) t = ∑ j ∈ s, held (g j) t := by
  unfold held
  split_ifs <;> simp

theorem sum_stockProfit_le {T : ℕ} {c : ℝ} (hc : 0 ≤ c) {J : Type} (s : Finset J)
    (g : J → Fin T → ℝ) (x : Fin T → ℤˣ) :
    ∑ j ∈ s, stockProfit c (g j) x ≤ stockProfit c (fun t => ∑ j ∈ s, g j t) x := by
  have h1 : ∑ t ∈ Finset.range (T + 1), |held (fun r => ∑ j ∈ s, g j r) (t + 1) -
      held (fun r => ∑ j ∈ s, g j r) t| ≤
        ∑ j ∈ s, ∑ t ∈ Finset.range (T + 1), |held (g j) (t + 1) - held (g j) t| := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [held_sum, held_sum, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  simp only [stockProfit, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  have h3 : ∑ t, (∑ j ∈ s, g j t) * ((x t : ℤ) : ℝ) = ∑ j ∈ s, ∑ t, g j t * ((x t : ℤ) : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_mul _ _ _
  rw [h3]
  linarith

/-- The position path that plays `p` during the `b` ticks after tick `o` and is flat otherwise. -/
noncomputable def place (T o : ℕ) {b : ℕ} (p : Fin b → ℝ) (t : Fin T) : ℝ :=
  if h : o ≤ t ∧ t - o < b then p ⟨t - o, h.2⟩ else 0

theorem held_place {T o b : ℕ} (hT : o + b ≤ T) (p : Fin b → ℝ) (t : ℕ) :
    held (place T o p) t = held p (t - o) := by
  unfold held place
  by_cases h1 : 1 ≤ t ∧ t - 1 < T
  · by_cases h2 : 1 ≤ t - o ∧ t - o - 1 < b
    · have h3 : o ≤ t - 1 ∧ t - 1 - o < b := by omega
      simp only [h1, h2, h3, and_self, dite_true]
      congr 2; omega
    · have h3 : ¬ (o ≤ t - 1 ∧ t - 1 - o < b) := by omega
      simp only [h1, h2, h3, and_self, dite_true, dite_false]
  · have h2 : ¬ (1 ≤ t - o ∧ t - o - 1 < b) := by omega
    simp only [h1, h2, dite_false]

theorem held_of_lt {b : ℕ} (p : Fin b → ℝ) {t : ℕ} (ht : b < t) : held p t = 0 := by
  unfold held
  rw [dite_eq_right]
  omega

/-- The profit of a placed position path is the profit of the block. -/
theorem stockProfit_place {T o b : ℕ} (hT : o + b ≤ T) (c : ℝ) (p : Fin b → ℝ)
    (x : Fin T → ℤˣ) :
    stockProfit c (place T o p) x = stockProfit c p fun r : Fin b => extend x (o + r) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hT
  rw [stockProfit_eq, stockProfit_eq]
  simp only [held_place hT]
  have h0 : held p 0 = 0 := by simp [held]
  have h1 : ∑ t ∈ Finset.range T, held p (t + 1 - o) * ((extend x t : ℤ) : ℝ) =
      ∑ t ∈ Finset.range b, held p (t + 1) *
        ((extend (fun r : Fin b => extend x (o + r)) t : ℤ) : ℝ) := by
    rw [show Finset.range T = Finset.range (o + (b + r)) by rw [hr, add_assoc],
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range o),
      Finset.sum_eq_zero (s := Finset.range r), zero_add, add_zero]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      rw [show o + t + 1 - o = t + 1 by omega]
      congr 3
      simp [extend, ht']
    · intro t _
      rw [held_of_lt p (by omega), zero_mul]
    · intro t ht
      have ht' := Finset.mem_range.1 ht
      rw [show t + 1 - o = 0 by omega, h0, zero_mul]
  have h2 : ∑ t ∈ Finset.range (T + 1), |held p (t + 1 - o) - held p (t - o)| =
      ∑ t ∈ Finset.range (b + 1), |held p (t + 1) - held p t| := by
    rw [show T + 1 = o + (b + 1 + r) by omega, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range o), Finset.sum_eq_zero (s := Finset.range r),
      zero_add, add_zero]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show o + t + 1 - o = t + 1 by omega, show o + t - o = t by omega]
    · intro t _
      rw [held_of_lt p (by omega), held_of_lt p (by omega)]
      simp
    · intro t ht
      have ht' := Finset.mem_range.1 ht
      rw [show t + 1 - o = 0 by omega, show t - o = 0 by omega]
      simp
  rw [h1, h2]

end CausalTradingFairSubmarkets
