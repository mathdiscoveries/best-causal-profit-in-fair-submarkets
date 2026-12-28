/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Process
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moments of the profit

A strategy for one stock is a causal map from tick histories to positions. Let
`c ≥ 0` and `β > 0`. Both bounds concern averages of `exp (β · profit + gainSum)`, where `gainSum` is the
sum of the constants of the cycles along the tick path, and neither bound depends on the horizon.
`mixture_lower` gives a random strategy for which the average over the strategies is at least a
positive number for every tick path. `strategy_upper` bounds the average over uniform tick paths from
above, for every causal strategy with positions in `[-1, 1]`.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- A causal strategy for one stock over `T` ticks: positions in `[-1, 1]`, where the position at
tick `t` depends only on the ticks of this stock strictly before `t`. -/
def IsStrategy {T : ℕ} (g : (Fin T → ℤˣ) → Fin T → ℝ) : Prop :=
  (∀ x t, |g x t| ≤ 1) ∧ ∀ (t : Fin T) (x y : Fin T → ℤˣ), (∀ s < t, x s = y s) → g x t = g y t

/-- A bound for the potentials of the positions `1`, `-1` and `0` at the depths below `M`. -/
noncomputable def potBound (c β : ℝ) (M : ℕ) : ℝ :=
  ∑ d ∈ Finset.range M, (|potL c β M 1 (d : ℝ)| + |potL c β M (-1) (d : ℝ)| +
    |potL c β M 0 (d : ℝ)|)

theorem potBound_nonneg (c β : ℝ) (M : ℕ) : 0 ≤ potBound c β M :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem abs_potL_le {c β : ℝ} {M : ℕ} {d : ℤ} (h0 : 0 ≤ d) (h1 : d + 1 ≤ M) {r : ℝ}
    (hr : r = 1 ∨ r = -1 ∨ r = 0) : |potL c β M r (d : ℝ)| ≤ potBound c β M := by
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have he : e ∈ Finset.range M := Finset.mem_range.2 (by exact_mod_cast h1)
  have h2 := Finset.single_le_sum (f := fun d : ℕ => |potL c β M 1 (d : ℝ)| +
    |potL c β M (-1) (d : ℝ)| + |potL c β M 0 (d : ℝ)|) (fun _ _ => by positivity) he
  refine le_trans ?_ h2
  push_cast
  have a1 := abs_nonneg (potL c β M 1 (e : ℝ))
  have a2 := abs_nonneg (potL c β M (-1) (e : ℝ))
  have a3 := abs_nonneg (potL c β M 0 (e : ℝ))
  rcases hr with rfl | rfl | rfl <;> linarith

/-- The cost of a position path in terms of the changes between consecutive ticks. -/
theorem stockProfit_ge {T : ℕ} {c : ℝ} (hc : 0 ≤ c) (p : ℕ → ℝ) (hp : ∀ t, |p t| ≤ 1)
    (x : Fin T → ℤˣ) :
    ∑ t ∈ Finset.range T, p t * ((extend x t : ℤ) : ℝ) -
        c * ∑ t ∈ Finset.range T, |p (t + 1) - p t| - 2 * c ≤
      stockProfit c (fun t : Fin T => p t) x := by
  rw [stockProfit_eq]
  have h1 : ∑ t ∈ Finset.range T, held (fun t : Fin T => p t) (t + 1) * ((extend x t : ℤ) : ℝ) =
      ∑ t ∈ Finset.range T, p t * ((extend x t : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.1 ht
    simp [held, this]
  have h2 : ∑ t ∈ Finset.range (T + 1), |held (fun t : Fin T => p t) (t + 1) -
      held (fun t : Fin T => p t) t| ≤ ∑ t ∈ Finset.range T, |p (t + 1) - p t| + 2 := by
    rw [Finset.sum_range_succ']
    have h3 : |held (fun t : Fin T => p t) (0 + 1) - held (fun t : Fin T => p t) 0| ≤ 1 := by
      have : held (fun t : Fin T => p t) 0 = 0 := by simp [held]
      rw [this, sub_zero]
      exact abs_held_le (fun t => hp t) _
    have h4 : ∀ t ∈ Finset.range T, |held (fun t : Fin T => p t) (t + 1 + 1) -
        held (fun t : Fin T => p t) (t + 1)| ≤ |p (t + 1) - p t| + if t = T - 1 then 1 else 0 := by
      intro t ht
      have ht' := Finset.mem_range.1 ht
      by_cases h : t + 1 < T
      · have e1 : held (fun t : Fin T => p t) (t + 1 + 1) = p (t + 1) := by simp [held, h]
        have e2 : held (fun t : Fin T => p t) (t + 1) = p t := by simp [held, ht']
        rw [e1, e2]
        split_ifs <;> linarith
      · have e1 : held (fun t : Fin T => p t) (t + 1 + 1) = 0 := by simp [held, h]
        have e2 : held (fun t : Fin T => p t) (t + 1) = p t := by simp [held, ht']
        rw [e1, e2, ite_eq_left (by omega), zero_sub, abs_neg]
        linarith [hp t, abs_nonneg (p (t + 1) - p t)]
    have h5 := Finset.sum_le_sum h4
    rw [Finset.sum_add_distrib] at h5
    have h6 : ∑ t ∈ Finset.range T, (if t = T - 1 then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    linarith
  rw [h1]
  have := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- The strategy determined by an initial relative position and the coins. -/
noncomputable def mixStrategy (M : ℕ) {T : ℕ} (w : ℤˣ × (Fin T → Bool × Bool))
    (x : Fin T → ℤˣ) (t : Fin T) : ℝ :=
  (((posAt M (extend x) w.1 (extendCoins w.2) t : ℤˣ) : ℤ) : ℝ)

theorem extend_congr {T : ℕ} {x y : Fin T → ℤˣ} {t : Fin T} (h : ∀ s < t, x s = y s) :
    ∀ s < (t : ℕ), extend x s = extend y s := fun s hs => by
  have hsT : s < T := hs.trans t.2
  simp only [extend, hsT, dite_true]
  exact h ⟨s, hsT⟩ hs

theorem isStrategy_mix (M : ℕ) {T : ℕ} (w : ℤˣ × (Fin T → Bool × Bool)) :
    IsStrategy (mixStrategy M w) := by
  refine ⟨fun x t => (abs_tick _).le, fun t x y h => ?_⟩
  unfold mixStrategy posAt
  rw [stateAt_congr M 0 (extend_congr h),
    relAt_congr M w.1 (extend_congr h) (fun _ _ => rfl)]

/-- The pointwise lower bound that replaces Lemma 5 of the written proof in the coding step. The
exponent contains the constants of the cycles beside `β` times the profit. -/
theorem mixture_lower {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (T : ℕ) :
    ∃ m : ℤˣ × (Fin T → Bool × Bool) → ℝ, (∀ w, 0 ≤ m w) ∧ ∑ w, m w = 1 ∧
      ∀ x : Fin T → ℤˣ, 1 ≤ ∑ w, m w *
        Real.exp (β * stockProfit c (mixStrategy (maxDepth c β) w x) x +
          gainSum c β (maxDepth c β) 0 (extend x) T +
            (2 * β * c + 2 * potBound c β (maxDepth c β))) := by
  obtain ⟨hgr, hle, -, hS⟩ := maxDepth_spec c β hc hβ
  have hf : Real.sinh (β * ((maxDepth c β : ℝ) - 2 * c)) ≤ maxDepth c β * Real.sinh β := hgr.1
  obtain ⟨hM, hM0⟩ := base_facts hle
  have hg : ((maxDepth c β : ℝ) + 1) * Real.sinh β ≤
      Real.sinh (β * ((maxDepth c β : ℝ) + 1 - 2 * c)) := by
    by_contra! h
    have h2 : maxDepth c β + 1 ≤ maxDepth c β := hgr.2 (by
      change Real.sinh _ ≤ _
      push_cast
      exact h.le)
    omega
  generalize maxDepth c β = M at *
  obtain ⟨n0, n1⟩ := nu_mem hβ hM hM0 hf hg
  obtain ⟨u0, u1⟩ := switchU_mem hβ hM hM0 hg
  obtain ⟨d0, d1⟩ := switchD_mem hβ hM hM0 hf hg
  have hwt : ∀ o, 0 ≤ wt c β M o := fun o => by unfold wt; split_ifs <;> linarith
  have hcoin : ∀ a, 0 ≤ coinWt c β M a := fun a => by
    unfold coinWt
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
  refine ⟨fun w => wt c β M w.1 * ∏ s, coinWt c β M (w.2 s), fun w =>
    mul_nonneg (hwt _) (Finset.prod_nonneg fun s _ => hcoin _), ?_, fun x => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [sum_prod_weights (J := Fin T) (coinWt c β M) (coinWt_sum c β M)]
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [wt, hne]
  · rw [← sum_mixture hβ hM hM0 hf hg (extend x) T, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (hwt _) (Finset.prod_nonneg fun s _ => hcoin _))
    rw [scoreSum_eq hβ hM hM0]
    have h1 := stockProfit_ge hc (fun t => (((posAt M (extend x) o (extendCoins a) t : ℤˣ) : ℤ) : ℝ))
      (fun t => (abs_tick _).le) x
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 le_rfl (by exact_mod_cast hM0) (extend x) T
    have h3 := (le_abs_self _).trans (abs_potL_le (c := c) (β := β) g0 g1
      (r := ((relAt M (extend x) o (extendCoins a) T : ℤ) : ℝ))
      (by rcases unit_cases (relAt M (extend x) o (extendCoins a) T) with h | h <;> simp [h]))
    have h4 := (neg_le_abs _).trans (abs_potL_le (c := c) (β := β) (d := 0) le_rfl
      (by exact_mod_cast hM0) (r := ((o : ℤ) : ℝ))
      (by rcases unit_cases o with h | h <;> simp [h]))
    push_cast at h4
    have e : mixStrategy M (o, a) x =
        fun t : Fin T => (((posAt M (extend x) o (extendCoins a) t : ℤˣ) : ℤ) : ℝ) := rfl
    rw [e]
    linarith

/-- The upper bound that replaces Lemma 4 of the written proof in the coding step. The exponent
contains the constants of the cycles beside `β` times the profit. -/
theorem strategy_upper {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) {T : ℕ}
    {g : (Fin T → ℤˣ) → Fin T → ℝ} (hg : IsStrategy g) :
    ∑ x : Fin T → ℤˣ, (1 / 2 : ℝ) ^ T * Real.exp (β * stockProfit c (g x) x +
      gainSum c β (maxDepth c β) 0 (extend x) T) ≤
        Real.exp (2 * potBound c β (maxDepth c β)) := by
  obtain ⟨hgr, hle, -, -⟩ := maxDepth_spec c β hc hβ
  have hf : Real.sinh (β * ((maxDepth c β : ℝ) - 2 * c)) ≤ maxDepth c β * Real.sinh β := hgr.1
  obtain ⟨hM, hM0⟩ := base_facts hle
  generalize maxDepth c β = M at *
  have hw : ∑ _a : ℤˣ, (1 / 2 : ℝ) = 1 := by simp
  have hd1 : (0 : ℤ) + 1 ≤ M := by exact_mod_cast hM0
  have h1 := prod_predictable_le (fun _ : ℤˣ => (1 / 2 : ℝ)) (fun _ => by norm_num) hw
    (fun t x u => Real.exp (score c β M (stateAt M 0 (extend x) t) (g x t) u))
    (fun t x u => (Real.exp_pos _).le)
    (fun t x => by
      obtain ⟨g0, g1⟩ := stateAt_mem hM0 le_rfl hd1 (extend x) t
      have := exp_score_sum_le hβ hM hM0 g0 g1 (hg.1 x t)
      rw [← Finset.mul_sum]
      linarith)
    (fun t x y h => by
      funext u
      rw [stateAt_congr M 0 (extend_congr h), hg.2 t x y h])
  have h2 : ∀ x : Fin T → ℤˣ, (1 / 2 : ℝ) ^ T * Real.exp (β * stockProfit c (g x) x +
      gainSum c β M 0 (extend x) T) ≤ Real.exp (2 * potBound c β M) *
        ((∏ _s : Fin T, (1 / 2 : ℝ)) *
          ∏ t : Fin T, Real.exp (score c β M (stateAt M 0 (extend x) t) (g x t) (x t))) := by
    intro x
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, mul_left_comm,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h3 := stockProfit_le_score hc hβ hM hM0 hf le_rfl hd1 (g x) x
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 le_rfl hd1 (extend x) T
    have h4 := (neg_le_abs _).trans (abs_potL_le (c := c) (β := β) g0 g1 (r := 0) (by simp))
    have h5 := (le_abs_self _).trans (abs_potL_le (c := c) (β := β) (d := 0) le_rfl hd1 (r := 0)
      (by simp))
    linarith
  refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h1

end CausalTradingFairSubmarkets
