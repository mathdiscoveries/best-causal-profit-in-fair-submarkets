/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Mass
public import CausalTradingFairSubmarkets.Cover
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codebooks and equal bins for one stock

`exists_code` is the coding step of Section 7 of the written proof. Fix a cost `c ≥ 0`, an
information rate `R` with `0 < R < r_c` and a tolerance `ε > 0`. For every sufficiently large block
length `b` it numbers the `2 ^ b` tick paths of a block by pairs `(w, u)`. A trader who knows only
`w` before the block has a causal strategy whose average profit over all paths is at least
`b (W_c(R) - ε)`. The index `w` has at most `b (R + ε)` bits.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

theorem stockProfit_lower {T : ℕ} (hT : 1 ≤ T) {c : ℝ} (hc : 0 ≤ c) {g : Fin T → ℝ}
    (hg : ∀ t, |g t| ≤ 1) (x : Fin T → ℤˣ) : -(T * (1 + 4 * c)) ≤ stockProfit c g x := by
  have hT0 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : -(T : ℝ) ≤ ∑ t, g t * ((x t : ℤ) : ℝ) := by
    have : ∑ t : Fin T, (-1 : ℝ) ≤ ∑ t, g t * ((x t : ℤ) : ℝ) :=
      Finset.sum_le_sum fun t _ => by
        have h2 : |g t * ((x t : ℤ) : ℝ)| ≤ 1 := by rw [abs_mul, abs_tick, mul_one]; exact hg t
        exact (abs_le.1 h2).1
    simpa using this
  have h2 : ∑ t ∈ Finset.range (T + 1), |held g (t + 1) - held g t| ≤ (T + 1) * 2 := by
    have : ∑ t ∈ Finset.range (T + 1), |held g (t + 1) - held g t| ≤
        ∑ _t ∈ Finset.range (T + 1), (2 : ℝ) := Finset.sum_le_sum fun t _ => by
      have h3 := abs_sub (held g (t + 1)) (held g t)
      linarith [abs_held_le hg (t + 1), abs_held_le hg t]
    simpa using this
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have h4 := mul_le_mul_of_nonneg_left hT0 hc
  rw [stockProfit]
  linarith

/-- The coding step of Section 7 of the written proof. -/
theorem exists_code {c R ε : ℝ} (hc : 0 ≤ c) (hR : R ∈ Set.Ioo 0 (threshold c)) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∃ a : ℕ, a ≤ b ∧ (a : ℝ) ≤ b * (R + ε) ∧
      ∃ (e : (Fin a → ZMod 2) × (Fin (b - a) → ZMod 2) ≃ (Fin b → ℤˣ))
        (g : (Fin a → ZMod 2) → (Fin b → ℤˣ) → Fin b → ℝ), (∀ w, IsStrategy (g w)) ∧
          b * (curve c R - ε) * 2 ^ b ≤
            ∑ x : Fin b → ℤˣ, stockProfit c (g (e.symm x).1 x) x := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨β, hβ, hRβ⟩, hW⟩ := curve_parametric c hc R hR
  have hWβ := hW β hβ hRβ
  rw [(hasDerivAt_psi hc hβ).deriv] at hRβ hWβ
  set ρ : ℝ := psiSlope c β with hρ
  rw [hWβ]
  have hR1 : R < 1 := hR.2.trans_le (threshold_mem c).2
  -- the parameters
  set ε' : ℝ := min ε (1 - R) / 2 with hε'
  have hm0 : 0 < min ε (1 - R) := lt_min hε (sub_pos.2 hR1)
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : 2 * ε' ≤ ε := by linarith [min_le_left ε (1 - R)]
  have hε'2 : 2 * ε' ≤ 1 - R := by linarith [min_le_right ε (1 - R)]
  set ε₂ : ℝ := min (ε / 2) (ε' * Real.log 2 / 2) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂1 : ε₂ ≤ ε / 2 := min_le_left _ _
  have hε₂2 : ε₂ ≤ ε' * Real.log 2 / 2 := min_le_right _ _
  set D : ℝ := |ρ| + (1 + 4 * c) with hD
  have hD0 : 0 < D := by positivity
  set δ : ℝ := ε / (6 * D) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδD : 3 * δ * D = ε / 2 := by rw [hδ]; field_simp; norm_num
  obtain ⟨l, hl2⟩ := exists_pow_lt_of_lt_one hδ0 (show (1 / 2 : ℝ) < 1 by norm_num)
  -- the eventual conditions
  have t1 : Tendsto (fun b : ℕ => (b : ℝ) * ε') atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hε'0
  have t2 : Tendsto (fun b : ℕ => Real.exp (b * (ε' * Real.log 2 / 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have t3 : Tendsto (fun b : ℕ => Real.exp (-Real.exp (b * (ε' * Real.log 2 / 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t2)
  filter_upwards [good_weight hc hβ hε₂0 hδ0, t1.eventually_ge_atTop ((l : ℝ) + 1),
    t3.eventually (ge_mem_nhds hδ0), eventually_ge_atTop 1] with b hgood hb1 hb2 hb3
  obtain ⟨m, g, B, hm0', hm1, hg, hB, hE⟩ := hgood
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  set a' : ℕ := ⌈(b : ℝ) * (R + ε')⌉₊ with ha'
  have ha'1 : (b : ℝ) * (R + ε') ≤ a' := Nat.le_ceil _
  have ha'2 : (a' : ℝ) < b * (R + ε') + 1 := Nat.ceil_lt_add_one (by
    have := hR.1; positivity)
  have ha1 : ((a' + l : ℕ) : ℝ) ≤ b * (R + 2 * ε') := by push_cast; linarith
  have ha2 : a' + l ≤ b := by
    have : ((a' + l : ℕ) : ℝ) ≤ b := ha1.trans (mul_le_of_le_one_right hb0 (by linarith))
    exact_mod_cast this
  refine ⟨a' + l, ha2, ha1.trans (mul_le_mul_of_nonneg_left (by linarith) hb0), ?_⟩
  classical
  -- the cover
  set p : ℝ := Real.exp (-(b * (β * ρ - psi c β + ε₂))) with hp
  have hp1 : p ≤ 1 := by
    rw [hp, Real.exp_le_one_iff, ← hRβ]
    have h1 : 0 ≤ (b : ℝ) * (R * Real.log 2 + ε₂) :=
      mul_nonneg hb0 (add_nonneg (mul_pos hR.1 hl).le hε₂0.le)
    linarith
  obtain ⟨j, hj⟩ := exists_cover m hm0' hm1
    (fun w x => b * (ρ - ε₂) ≤ stockProfit c (g w x) x) (Finset.univ \ B) hp1
    (fun x hx => hE x (Finset.mem_sdiff.1 hx).2) (2 ^ a')
  have hN : 0 < 2 ^ a' := by positivity
  have : Nonempty (Fin (2 ^ a')) := ⟨⟨0, hN⟩⟩
  have hcardX : Fintype.card (Fin b → ℤˣ) = 2 ^ b := by simp
  have hunc : (((Finset.univ \ B).filter fun x => ∀ i, ¬ b * (ρ - ε₂) ≤
      stockProfit c (g (j i) x) x).card : ℝ) ≤ δ * 2 ^ b := by
    refine hj.trans ?_
    have h1 : (1 - p) ^ (2 ^ a') ≤ δ := by
      have h2 : (1 - p) ^ (2 ^ a') ≤ Real.exp (-p) ^ (2 ^ a') :=
        pow_le_pow_left₀ (sub_nonneg.2 hp1) (Real.one_sub_le_exp_neg p) _
      refine (h2.trans ?_).trans hb2
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 : Real.exp (b * (ε' * Real.log 2 / 2)) ≤ ((2 ^ a' : ℕ) : ℝ) * p := by
        have h4 : ((2 ^ a' : ℕ) : ℝ) = Real.exp (a' * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]; push_cast; rfl
        rw [h4, hp, ← Real.exp_add, ← hRβ]
        refine Real.exp_le_exp.2 ?_
        have h5 := mul_le_mul_of_nonneg_right ha'1 hl.le
        have h6 := mul_le_mul_of_nonneg_left hε₂2 hb0
        linarith
      linarith
    have h2 : ((Finset.univ \ B).card : ℝ) ≤ 2 ^ b := by
      have := Finset.card_le_univ (Finset.univ \ B)
      rw [hcardX] at this
      exact_mod_cast this
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hδ0.le
  -- the label of a path
  let f : (Fin b → ℤˣ) → Fin (2 ^ a') := fun x =>
    if h : ∃ i, b * (ρ - ε₂) ≤ stockProfit c (g (j i) x) x then h.choose else ⟨0, hN⟩
  have hf : ∀ x, (∃ i, b * (ρ - ε₂) ≤ stockProfit c (g (j i) x) x) →
      b * (ρ - ε₂) ≤ stockProfit c (g (j (f x)) x) x := fun x h => by
    have e : f x = h.choose := by simp only [f, h, dite_true]
    rw [e]
    exact h.choose_spec
  obtain ⟨e, j', hmis⟩ := exists_equal_bins (W := Fin (a' + l) → ZMod 2)
    (U := Fin (b - (a' + l)) → ZMod 2) f (by
      simp only [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, ZMod.card]
      rw [← pow_add, Nat.add_sub_cancel' ha2])
  refine ⟨e, fun w => g (j (j' w)), fun w => hg _, ?_⟩
  have hmis' : ((Finset.univ.filter fun x => f x ≠ j' (e.symm x).1).card : ℝ) ≤ δ * 2 ^ b := by
    have h1 : (Finset.univ.filter fun x => f x ≠ j' (e.symm x).1).card =
        (Finset.univ.filter fun q : (Fin (a' + l) → ZMod 2) × (Fin (b - (a' + l)) → ZMod 2) =>
          f (e q) ≠ j' q.1).card := by
      refine (Finset.card_bij (fun q _ => e q) ?_ (fun _ _ _ _ h => e.injective h) ?_).symm
      · intro q hq
        simpa using hq
      · intro x hx
        exact ⟨e.symm x, by simpa using hx, by simp⟩
    rw [h1]
    have h2 := (Nat.cast_le (α := ℝ)).2 hmis
    refine h2.trans ?_
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    have h3 : (2 : ℝ) ^ b = 2 ^ a' * 2 ^ (b - (a' + l)) * 2 ^ l := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h3]
    have h4 : 1 ≤ δ * 2 ^ l := by
      have := mul_le_mul_of_nonneg_right hl2.le (show 0 ≤ (2 : ℝ) ^ l by positivity)
      rwa [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow] at this
    have h5 := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ (2 : ℝ) ^ a' * 2 ^ (b - (a' + l)) by positivity)
    linarith
  -- the average profit
  set Bad : Finset (Fin b → ℤˣ) := B ∪ ((Finset.univ \ B).filter fun x => ∀ i, ¬ b * (ρ - ε₂) ≤
    stockProfit c (g (j i) x) x) ∪ (Finset.univ.filter fun x => f x ≠ j' (e.symm x).1) with hBad
  have hBadc : (Bad.card : ℝ) ≤ 3 * δ * 2 ^ b := by
    have h1 := (Finset.card_union_le (B ∪ ((Finset.univ \ B).filter fun x => ∀ i,
      ¬ b * (ρ - ε₂) ≤ stockProfit c (g (j i) x) x))
      (Finset.univ.filter fun x => f x ≠ j' (e.symm x).1)).trans
        (add_le_add_left (Finset.card_union_le _ _) _)
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2
    linarith
  have hpt : ∀ x : Fin b → ℤˣ, b * (ρ - ε₂) - (if x ∈ Bad then b * D else 0) ≤
      stockProfit c (g (j (j' (e.symm x).1)) x) x := by
    intro x
    split_ifs with hx
    · have h1 := stockProfit_lower hb3 hc ((hg (j (j' (e.symm x).1))).1 x) x
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self ρ) hb0
      have h3 := mul_nonneg hb0 hε₂0.le
      rw [hD]
      linarith
    · rw [sub_zero]
      simp only [hBad, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_or, not_and, not_forall, not_not] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      rw [← h3]
      exact hf x (h2 h1)
  refine le_trans ?_ (Finset.sum_le_sum fun x _ => hpt x)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right hBadc (mul_nonneg hb0 hD0.le)
  have h2 : 3 * δ * 2 ^ b * (b * D) = ε / 2 * (2 ^ b * b) := by rw [← hδD]; ring
  have h3 := mul_le_mul_of_nonneg_right hε₂1 (show 0 ≤ (2 : ℝ) ^ b * b by positivity)
  linarith

end CausalTradingFairSubmarkets
