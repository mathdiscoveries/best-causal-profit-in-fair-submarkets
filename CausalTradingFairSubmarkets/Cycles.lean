/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Potential
public import CausalTradingFairSubmarkets.Market
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orientation and depth along a path

The state of Section 2 of the written proof is a pair of an orientation `s = ±1` and a depth `d`.
The file defines the state, the constant collected at the end of a cycle, and the one-step score of
a position. For the two bounds let `c ≥ 0`, `β > 0` and `M = M_c(β)`. The first cycle may start at any
integer depth `d₀` with `0 ≤ d₀ ≤ M - 1`, and the depth then stays in this range. Along a path the
scores add up to at least `β` times the profit without the closing trade, plus the constants of the
cycles, plus the difference of two potentials (`score_sum_ge`). For a position in `[-1, 1]` the
exponentials of the scores of the two possible ticks add up to at most `2` (`exp_score_sum_le`).
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- One step of the state `z = (s, d)`. The tick `u` changes the depth to `d - s u`. At `-1` the
depth is reset to `0`. At `M` the depth is reset to `0` and the orientation is reversed. -/
def step (M : ℕ) (z : ℤˣ × ℤ) (u : ℤˣ) : ℤˣ × ℤ :=
  if z.2 - ((z.1 * u : ℤˣ) : ℤ) = -1 then (z.1, 0)
  else if z.2 - ((z.1 * u : ℤˣ) : ℤ) = M then (-z.1, 0)
  else (z.1, z.2 - ((z.1 * u : ℤˣ) : ℤ))

/-- The constant `log κ_U` or `log κ_D` if the tick `u` ends a cycle, and `0` otherwise. -/
noncomputable def gain (c β : ℝ) (M : ℕ) (z : ℤˣ × ℤ) (u : ℤˣ) : ℝ :=
  if z.2 - ((z.1 * u : ℤˣ) : ℤ) = -1 then Real.log (kapU c β M)
  else if z.2 - ((z.1 * u : ℤˣ) : ℤ) = M then Real.log (kapD c β M)
  else 0

/-- The state after `t` ticks of the sequence `x`, started from orientation `1` and depth `d₀`. -/
def stateAt (M : ℕ) (d₀ : ℤ) (x : ℕ → ℤˣ) : ℕ → ℤˣ × ℤ
  | 0 => (1, d₀)
  | t + 1 => step M (stateAt M d₀ x t) (x t)

/-- The score of the position `p` for the tick `u` in the state `z`. -/
noncomputable def score (c β : ℝ) (M : ℕ) (z : ℤˣ × ℤ) (p : ℝ) (u : ℤˣ) : ℝ :=
  β * p * ((u : ℤ) : ℝ) + gain c β M z u +
    potL c β M (((step M z u).1 : ℤ) * p) (step M z u).2 - potL c β M ((z.1 : ℤ) * p) z.2

theorem step_mem {M : ℕ} (hM0 : 0 < M) {z : ℤˣ × ℤ} (h0 : 0 ≤ z.2) (h1 : z.2 + 1 ≤ M) (u : ℤˣ) :
    0 ≤ (step M z u).2 ∧ (step M z u).2 + 1 ≤ M := by
  unfold step
  rcases Int.units_eq_one_or (z.1 * u) with h | h <;> rw [h] <;> split_ifs <;> simp at * <;> omega

theorem stateAt_mem {M : ℕ} (hM0 : 0 < M) {d₀ : ℤ} (h0 : 0 ≤ d₀) (h1 : d₀ + 1 ≤ M) (x : ℕ → ℤˣ)
    (t : ℕ) : 0 ≤ (stateAt M d₀ x t).2 ∧ (stateAt M d₀ x t).2 + 1 ≤ M := by
  induction t with
  | zero => exact ⟨h0, h1⟩
  | succ t ih => exact step_mem hM0 ih.1 ih.2 _

/-- The state after `t` ticks uses only the first `t` ticks. -/
theorem stateAt_congr (M : ℕ) (d₀ : ℤ) {x y : ℕ → ℤˣ} {t : ℕ} (h : ∀ s < t, x s = y s) :
    stateAt M d₀ x t = stateAt M d₀ y t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stateAt, stateAt, ih fun s hs => h s (hs.trans t.lt_succ_self),
      h t t.lt_succ_self]

section

variable {c β : ℝ} {M : ℕ}

/-- The boundary values of Lemma 3(b) remove the case distinction at the end of a cycle. -/
theorem score_eq (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (z : ℤˣ × ℤ) (p : ℝ) (u : ℤˣ) :
    score c β M z p u = β * p * ((u : ℤ) : ℝ) +
      potL c β M ((z.1 : ℤ) * p) (z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) -
        potL c β M ((z.1 : ℤ) * p) z.2 := by
  unfold score gain step
  split_ifs with h1 h2
  · rw [h1]
    push_cast
    rw [potL_bot hβ hM hM0]
    ring
  · rw [h2]
    push_cast
    rw [potL_top hβ hM hM0]
    simp only [neg_mul]
    ring
  · ring

theorem exp_score_sum_le (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {z : ℤˣ × ℤ} (h0 : 0 ≤ z.2)
    (h1 : z.2 + 1 ≤ M) {p : ℝ} (hp : |p| ≤ 1) :
    ∑ u : ℤˣ, Real.exp (score c β M z p u) ≤ 2 := by
  have hz0 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hz1 : (z.2 : ℝ) + 1 ≤ M := by exact_mod_cast h1
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  rw [huniv, Finset.sum_pair (by decide), score_eq hβ hM hM0, score_eq hβ hM hM0]
  rcases Int.units_eq_one_or z.1 with h | h
  · have := potL_step hβ hM hM0 hp hz0 hz1
    rw [h]
    push_cast
    simp only [one_mul, mul_one, mul_neg, sub_neg_eq_add]
    exact this
  · have := potL_step hβ hM hM0 (r := -p) (by rwa [abs_neg]) hz0 hz1
    rw [h]
    push_cast
    simp only [one_mul, mul_one, mul_neg, sub_neg_eq_add, neg_mul, neg_neg] at this ⊢
    linarith

theorem score_le (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {z : ℤˣ × ℤ} (h0 : 0 ≤ z.2)
    (h1 : z.2 + 1 ≤ M) {p : ℝ} (hp : |p| ≤ 1) (u : ℤˣ) : score c β M z p u ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le two_pos]
  exact (Finset.single_le_sum (fun v _ => (Real.exp_pos (score c β M z p v)).le)
    (Finset.mem_univ u)).trans (exp_score_sum_le hβ hM hM0 h0 h1 hp)

/-- The telescoping sum of Step 1 of Lemma 4 of the written proof, for real positions. -/
theorem score_sum_ge (hc : 0 ≤ c) (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β) {d₀ : ℤ} (h0 : 0 ≤ d₀)
    (h1 : d₀ + 1 ≤ M) (x : ℕ → ℤˣ) (p : ℕ → ℝ) (hp : p 0 = 0) (m : ℕ) :
    β * (∑ t ∈ Finset.range m, p (t + 1) * ((x t : ℤ) : ℝ) -
        c * ∑ t ∈ Finset.range m, |p (t + 1) - p t|) +
      ∑ t ∈ Finset.range m, gain c β M (stateAt M d₀ x t) (x t) +
      potL c β M (((stateAt M d₀ x m).1 : ℤ) * p m) (stateAt M d₀ x m).2 - potL c β M 0 d₀ ≤
    ∑ t ∈ Finset.range m, score c β M (stateAt M d₀ x t) (p (t + 1)) (x t) := by
  induction m with
  | zero => simp [stateAt, hp]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 h0 h1 x m
    have hz0 : (0 : ℝ) ≤ (stateAt M d₀ x m).2 := by exact_mod_cast g0
    have hz1 : ((stateAt M d₀ x m).2 : ℝ) + 1 ≤ M := by exact_mod_cast g1
    have h2 := potL_sub_le hc hβ hM hM0 hf (((stateAt M d₀ x m).1 : ℤ) * p (m + 1))
      (((stateAt M d₀ x m).1 : ℤ) * p m) hz0 hz1
    have h3 : |(((stateAt M d₀ x m).1 : ℤ) : ℝ) * p (m + 1) -
        (((stateAt M d₀ x m).1 : ℤ) : ℝ) * p m| = |p (m + 1) - p m| := by
      rw [← mul_sub, abs_mul, abs_tick, one_mul]
    rw [h3] at h2
    have h4 : score c β M (stateAt M d₀ x m) (p (m + 1)) (x m) =
        β * p (m + 1) * ((x m : ℤ) : ℝ) + gain c β M (stateAt M d₀ x m) (x m) +
          potL c β M (((stateAt M d₀ x (m + 1)).1 : ℤ) * p (m + 1)) (stateAt M d₀ x (m + 1)).2 -
            potL c β M (((stateAt M d₀ x m).1 : ℤ) * p (m + 1)) (stateAt M d₀ x m).2 := rfl
    rw [h4]
    linarith

/-- The boundary values of `v` absorb the constants at the end of a cycle. -/
theorem gain_add_potV (hc : 0 ≤ c) (hβ : 0 < β) (hMd : M = maxDepth c β) (z : ℤˣ × ℤ) (u : ℤˣ) :
    gain c β M z u + potV c β M (step M z u).2 =
      potV c β M (z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) := by
  unfold gain step
  split_ifs with h1 h2
  · rw [h1]; push_cast; rw [potV_zero, potV_bot, add_zero]
  · rw [h2]; push_cast; rw [potV_zero, add_zero, hMd, potV_top hc hβ]
  · simp

/-- The one-step drift under fair ticks of the constants collected so far plus the quadratic
potential at the current depth. This replaces Lemma 2 of the written proof. -/
theorem gain_potV_sum (hc : 0 ≤ c) (hβ : 0 < β) (hMd : M = maxDepth c β) (z : ℤˣ × ℤ) :
    ∑ u : ℤˣ, (gain c β M z u + potV c β M (step M z u).2) = 2 * (potV c β M z.2 - psi c β) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  simp only [gain_add_potV hc hβ hMd]
  rw [huniv, Finset.sum_pair (by decide), ← potV_step]
  rcases Int.units_eq_one_or z.1 with h | h <;> rw [h] <;> push_cast <;>
    simp only [sub_neg_eq_add]
  ring

end

end CausalTradingFairSubmarkets
