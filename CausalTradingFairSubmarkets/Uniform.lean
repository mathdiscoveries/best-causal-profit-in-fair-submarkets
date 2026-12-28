/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Market
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform laws under homomorphisms, bijections and truncation

Additions to the facts on `uniformOn`, and the bound of the entropy deficit by the largest
probability. They are used for the coded market.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

open scoped ENNReal

/-- The additive form of `uniformOn_map_hom`. -/
theorem uniformOn_map_addHom {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) : (uniformOn G).map f = uniformOn H := by
  classical
  have key : ∀ y, (uniformOn G).map f y = (uniformOn G).map f 0 := by
    intro y
    obtain ⟨g, rfl⟩ := hf y
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Fintype.sum_equiv (Equiv.addLeft (-g)) _ _ fun x => ?_
    have : f g = f x ↔ 0 = f (-g + x) := by
      rw [map_add, map_neg, eq_neg_add_iff_add_eq, add_zero]
    simp [uniformOn, this]
  have hsum := ((uniformOn G).map f).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl (fun y _ => key y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  ext y
  rw [key y]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

theorem uniformOn_apply (Ω : Type) [Fintype Ω] [Nonempty Ω] (x : Ω) :
    uniformOn Ω x = ((Fintype.card Ω : ℕ) : ℝ≥0∞)⁻¹ := rfl

theorem uniformOn_toReal (Ω : Type) [Fintype Ω] [Nonempty Ω] (x : Ω) :
    (uniformOn Ω x).toReal = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [uniformOn_apply]; simp

theorem uniformOn_map_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) : (uniformOn A).map e = uniformOn B := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm y)]
  · simp [uniformOn_apply, Fintype.card_congr e]
  · intro x _ hx
    rw [ite_eq_right]
    rintro rfl
    simp at hx
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Used for the deficit of the coded market, whose paths `X` determine the random bits `g` of the
complete blocks. -/
theorem map_apply_le {Ω A B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B] (X : Ω → A)
    (g : Ω → B) (hg : (uniformOn Ω).map g = uniformOn B) (h : ∀ w w', X w = X w' → g w = g w')
    (x : A) : (uniformOn Ω).map X x ≤ ((Fintype.card B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  by_cases hx : ∃ w, X w = x
  · obtain ⟨w₀, rfl⟩ := hx
    rw [← uniformOn_apply B (g w₀), ← hg, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h1 : X w₀ = X w
    · simp [h1, h w₀ w h1]
    · simp [h1]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
    · exact zero_le
    · intro w _
      rw [ite_eq_right]
      rintro rfl
      exact hx ⟨w, rfl⟩

/-- If every path has probability at most `2 ^ (-m)`, the deficit is at most `n T - m`. -/
theorem deficit_le_of_prob_le {n T : ℕ} (P : PMF (Path n T)) (m : ℕ)
    (h : ∀ x, (P x).toReal ≤ ((2 : ℝ) ^ m)⁻¹) : deficit P ≤ (n : ℝ) * T - m := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ∀ x, (P x).toReal * (m * Real.log 2) ≤ Real.negMulLog (P x).toReal := by
    intro x
    rcases (ENNReal.toReal_nonneg (a := P x)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h2 := Real.log_le_log h0 (h x)
      rw [Real.log_inv, Real.log_pow] at h2
      rw [Real.negMulLog]
      have := mul_le_mul_of_nonneg_left h2 h0.le
      linarith
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  rw [← Finset.sum_mul, sum_toReal, one_mul] at h2
  have h3 : (m : ℝ) ≤ (∑ x, Real.negMulLog (P x).toReal) / Real.log 2 := by
    rwa [le_div_iff₀ hl]
  unfold deficit
  linarith

/-- A `K`-fair law has deficit at most `(n - |S|) T` for every member `S` of `K`. -/
theorem deficit_le_of_isFair {n T : ℕ} {K : Finset (Finset (Fin n))} {P : PMF (Path n T)}
    (hP : IsFair K P) {S : Finset (Fin n)} (hS : S ∈ K) :
    deficit P ≤ ((n : ℝ) - S.card) * T := by
  classical
  have h := deficit_le_of_prob_le P (S.card * T) fun x => by
    have h1 := hP S hS fun i => x i
    have h2 : P x ≤ P.map (fun (x : Path n T) (i : S) => x i) (fun i => x i) := by
      rw [PMF.map_apply]
      refine le_trans ?_ (ENNReal.le_tsum x)
      simp
    rw [h1] at h2
    have h3 := ENNReal.toReal_mono (by simp) h2
    simpa using h3
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end CausalTradingFairSubmarkets
