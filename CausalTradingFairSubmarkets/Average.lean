/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages over product measures

Sums over all functions from a finite index set to a finite alphabet, weighted by a product of
probability weights. `sum_update_avg` averages over one coordinate, and `prod_predictable_le` bounds
the mean of a product of nonnegative predictable factors by `1`, when each factor has mean at most
`1` over its own coordinate. They carry the conditional expectations
of the written proof.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- Averaging over the coordinate `t` when the summand does not use it in any other way. -/
theorem sum_update_avg {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (w : A → ℝ)
    (hw : ∑ a, w a = 1) (t : J) (F : (J → A) → A → ℝ)
    (hF : ∀ x a b, F (Function.update x t b) a = F x a) :
    ∑ x : J → A, (∏ s, w (x s)) * F x (x t) =
      ∑ x : J → A, (∏ s, w (x s)) * ∑ a, w a * F x a := by
  have h1 : ∑ x : J → A, (∏ s, w (x s)) * F x (x t) =
      ∑ q : (J → A) × A, (∏ s, w (q.1 s)) * F q.1 (q.1 t) * w q.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only
    rw [← Finset.mul_sum, hw, mul_one]
  have h2 : ∑ x : J → A, (∏ s, w (x s)) * ∑ a, w a * F x a =
      ∑ q : (J → A) × A, (∏ s, w (q.1 s)) * (w q.2 * F q.1 q.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2]
  let e : (J → A) × A → (J → A) × A := fun q => (Function.update q.1 t q.2, q.1 t)
  have he : Function.Involutive e := fun q => by simp [e]
  refine (Fintype.sum_equiv he.toPerm _ _ fun q => ?_).symm
  obtain ⟨x, a⟩ := q
  have hprod : ∀ y : J → A, ∏ s, w (y s) = w (y t) * ∏ s ∈ Finset.univ.erase t, w (y s) :=
    fun y => (Finset.mul_prod_erase _ (fun s => w (y s)) (Finset.mem_univ t)).symm
  have h3 : ∏ s ∈ Finset.univ.erase t, w (Function.update x t a s) =
      ∏ s ∈ Finset.univ.erase t, w (x s) :=
    Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  simp only [Function.Involutive.coe_toPerm, e, Function.update_self]
  rw [hF, hprod (Function.update x t a), h3, hprod x, Function.update_self]
  ring

/-- The weights of a product measure add up to `1`. -/
theorem sum_prod_weights {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (w : A → ℝ)
    (hw : ∑ a, w a = 1) : ∑ x : J → A, ∏ s, w (x s) = 1 := by
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ (fun _ : J => w)]
  simp [hw]

/-- The mean of a product of nonnegative predictable factors, each with mean at most `1` over its own
coordinate, is at most `1`. It is applied to likelihood ratios. -/
theorem prod_predictable_le {T : ℕ} {A : Type} [Fintype A] (w : A → ℝ) (h0 : ∀ a, 0 ≤ w a)
    (hw : ∑ a, w a = 1) (Z : Fin T → (Fin T → A) → A → ℝ) (hZ0 : ∀ t x a, 0 ≤ Z t x a)
    (hZ : ∀ t x, ∑ a, w a * Z t x a ≤ 1)
    (hpred : ∀ t x y, (∀ s < t, x s = y s) → Z t x = Z t y) :
    ∑ x : Fin T → A, (∏ s, w (x s)) * ∏ t, Z t x (x t) ≤ 1 := by
  let Y : (Fin T → A) → ℕ → ℝ := fun x m => if h : m < T then Z ⟨m, h⟩ x (x ⟨m, h⟩) else 1
  have hY0 : ∀ x m, 0 ≤ Y x m := fun x m => by
    by_cases h : m < T <;> simp [Y, h, hZ0]
  have key : ∀ m ≤ T, ∑ x : Fin T → A, (∏ s, w (x s)) * ∏ t ∈ Finset.range m, Y x t ≤ 1 := by
    intro m
    induction m with
    | zero => intro _; simp [sum_prod_weights w hw]
    | succ m ih =>
      intro hm
      have hmT : m < T := hm
      have hcong : ∀ (x y : Fin T → A), (∀ s : Fin T, s < ⟨m, hmT⟩ → x s = y s) →
          ∏ t ∈ Finset.range m, Y x t = ∏ t ∈ Finset.range m, Y y t := by
        intro x y hxy
        refine Finset.prod_congr rfl fun t ht => ?_
        clear ih
        have htm : t < m := Finset.mem_range.1 ht
        have htT : t < T := htm.trans hmT
        simp only [Y, htT, dite_true]
        rw [hxy ⟨t, htT⟩ htm, hpred ⟨t, htT⟩ x y fun s hs => hxy s (hs.trans htm)]
      have hupd : ∀ (x : Fin T → A) (b : A) (s : Fin T), s < ⟨m, hmT⟩ →
          Function.update x ⟨m, hmT⟩ b s = x s := fun x b s hs =>
        Function.update_of_ne hs.ne _ _
      have h1 := sum_update_avg w hw ⟨m, hmT⟩
        (fun x a => (∏ t ∈ Finset.range m, Y x t) * Z ⟨m, hmT⟩ x a) (fun x a b => by
          rw [hcong _ _ (hupd x b), hpred _ _ _ (hupd x b)])
      have h2 : ∀ x, ∏ t ∈ Finset.range (m + 1), Y x t =
          (∏ t ∈ Finset.range m, Y x t) * Z ⟨m, hmT⟩ x (x ⟨m, hmT⟩) := fun x => by
        rw [Finset.prod_range_succ]; simp [Y, hmT]
      simp only [h2]
      rw [h1]
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (ih hmT.le)
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun s _ => h0 _)
      have h3 := mul_le_mul_of_nonneg_left (hZ ⟨m, hmT⟩ x)
        (Finset.prod_nonneg fun t (_ : t ∈ Finset.range m) => hY0 x t)
      rw [mul_one, Finset.mul_sum] at h3
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h3
      ring
  have h1 := key T le_rfl
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
  rw [Finset.prod_range]
  simp [Y]

/-- Gibbs' inequality: a density bounds the expectation of its logarithm. -/
theorem sum_mul_log_le {Ω : Type} [Fintype Ω] (p Z : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (hZ : ∀ x, 0 < Z x) {a : ℝ} (ha : 0 < a) (hZ1 : a * ∑ x, Z x ≤ 1) :
    ∑ x, p x * Real.log (Z x) ≤ ∑ x, p x * Real.log (p x) - Real.log a := by
  have h1 : ∀ x, p x * (Real.log (Z x) + Real.log a) - p x * Real.log (p x) ≤ a * Z x - p x := by
    intro x
    rcases (hp x).eq_or_lt with h | h
    · rw [← h]; simpa using mul_nonneg ha.le (hZ x).le
    · have h2 := Real.log_le_sub_one_of_pos (show 0 < a * Z x / p x by have := hZ x; positivity)
      rw [Real.log_div (mul_pos ha (hZ x)).ne' h.ne', Real.log_mul ha.ne' (hZ x).ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h.le
      have h4 : p x * (a * Z x / p x - 1) = a * Z x - p x := by field_simp
      rw [h4] at h3
      linarith
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
  rw [← Finset.sum_mul, hp1, ← Finset.mul_sum] at h2
  linarith

end CausalTradingFairSubmarkets
