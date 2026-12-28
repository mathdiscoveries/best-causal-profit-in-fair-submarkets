/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Typical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weight of good strategies

Fix `c ≥ 0`, `β > 0`, `ε > 0` and `δ > 0`, and write `ψ` for `ψ_c`. At every sufficiently large
horizon `T` some mixture of strategies gives, for all but at most a fraction `δ` of the tick paths,
a weight of at least `exp (-T (β ψ'(β) - ψ(β) + ε))` to the strategies with profit at least
`T (ψ'(β) - ε)`. The proof compares the exponential moments at `β` and at two nearby parameters.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-- Two parameters at which the exponential moments separate the profits. -/
theorem exists_tilt {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < β ∧ psi c (β - h) + h * (psiSlope c β - ε) ≤ psi c β - h * ε / 2 ∧
      psi c (β + h) - h * (psiSlope c β + ε) ≤ psi c β - h * ε / 2 := by
  have h1 := (hasDerivAt_iff_isLittleO.1 (hasDerivAt_psi hc hβ)).def
    (show 0 < ε / 2 by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hh : 0 < min (r / 2) (β / 2) := by positivity
  refine ⟨min (r / 2) (β / 2), hh, by linarith [min_le_right (r / 2) (β / 2)], ?_, ?_⟩
  · have h2 := hball (y := β - min (r / 2) (β / 2)) (by
      rw [Real.dist_eq, show β - min (r / 2) (β / 2) - β = -min (r / 2) (β / 2) by ring, abs_neg,
        abs_of_pos hh]
      linarith [min_le_left (r / 2) (β / 2)])
    rw [show β - min (r / 2) (β / 2) - β = -min (r / 2) (β / 2) by ring, norm_neg,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, smul_eq_mul] at h2
    have := (abs_le.1 h2).2
    linarith
  · have h2 := hball (y := β + min (r / 2) (β / 2)) (by
      rw [Real.dist_eq, show β + min (r / 2) (β / 2) - β = min (r / 2) (β / 2) by ring,
        abs_of_pos hh]
      linarith [min_le_left (r / 2) (β / 2)])
    rw [show β + min (r / 2) (β / 2) - β = min (r / 2) (β / 2) by ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, smul_eq_mul] at h2
    have := (abs_le.1 h2).2
    linarith

/-- The pointwise comparison of exponentials. -/
theorem exp_split {β h a b p : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    Real.exp (β * p) ≤ (if a ≤ p then 1 else 0) * Real.exp (β * b) +
      Real.exp ((β - h) * p + h * a) + Real.exp ((β + h) * p - h * b) := by
  have e1 := Real.exp_pos (β * b)
  have e2 := Real.exp_pos ((β - h) * p + h * a)
  have e3 := Real.exp_pos ((β + h) * p - h * b)
  split_ifs with h1
  · rcases le_total p b with h2 | h2
    · have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hβ.le)
      linarith
    · have := Real.exp_le_exp.2 (show β * p ≤ (β + h) * p - h * b by nlinarith)
      linarith
  · have := Real.exp_le_exp.2 (show β * p ≤ (β - h) * p + h * a by nlinarith)
    linarith

/-- The weight of the good strategies for all but a small fraction of the tick paths. -/
theorem good_weight {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∃ (m : ℤˣ × (Fin T → Bool × Bool) → ℝ)
      (g : ℤˣ × (Fin T → Bool × Bool) → (Fin T → ℤˣ) → Fin T → ℝ)
      (B : Finset (Fin T → ℤˣ)), (∀ w, 0 ≤ m w) ∧ ∑ w, m w = 1 ∧ (∀ w, IsStrategy (g w)) ∧
        (B.card : ℝ) ≤ δ * 2 ^ T ∧ ∀ x ∉ B,
          Real.exp (-(T * (β * psiSlope c β - psi c β + ε))) ≤
            ∑ w, m w * (if T * (psiSlope c β - ε) ≤ stockProfit c (g w x) x then 1 else 0) := by
  set ε₁ : ℝ := ε / (β + 2) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁e : ε₁ * (β + 2) = ε := by rw [hε₁]; field_simp
  have hε₁1 : ε₁ ≤ ε := by nlinarith
  obtain ⟨h₀, hh, hhβ, t1, t2⟩ := exists_tilt hc hβ hε₁0
  set η : ℝ := min (h₀ * ε₁ / 16) ε₁ with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 16 * η ≤ h₀ * ε₁ := by linarith [min_le_left (h₀ * ε₁ / 16) ε₁]
  have hη2 : η ≤ ε₁ := min_le_right _ _
  have hβm : 0 < β - h₀ := by linarith
  have hβp : 0 < β + h₀ := by linarith
  have hδ5 : 0 < δ / 5 := by positivity
  set C : ℝ := 2 * β * c + 2 * potBound c β (maxDepth c β) with hC
  have hexp : Tendsto (fun T : ℕ => Real.exp (η * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη0)
  filter_upwards [typical_gain hc hβ hη0 hδ5, typical_gain hc hβm hη0 hδ5,
    typical_gain hc hβp hη0 hδ5, typical_moment hc hβm hη0 hδ5, typical_moment hc hβp hη0 hδ5,
    hexp.eventually_ge_atTop (3 * Real.exp C)] with T a1 a2 a3 a4 a5 a6
  obtain ⟨m, hm0, hm1, hmix⟩ := mixture_lower hc hβ T
  have hstr : ∀ w : ℤˣ × (Fin T → Bool × Bool), IsStrategy (mixStrategy (maxDepth c β) w) :=
    fun w => isStrategy_mix _ w
  have b4 := a4 m _ hm0 hm1 hstr
  have b5 := a5 m _ hm0 hm1 hstr
  classical
  refine ⟨m, fun w => mixStrategy (maxDepth c β) w,
    ((Finset.univ.filter fun x : Fin T → ℤˣ => η * T < |drift c β x + T * psi c β|) ∪
    (Finset.univ.filter fun x : Fin T → ℤˣ =>
      η * T < |drift c (β - h₀) x + T * psi c (β - h₀)|) ∪
    (Finset.univ.filter fun x : Fin T → ℤˣ =>
      η * T < |drift c (β + h₀) x + T * psi c (β + h₀)|)) ∪
    ((Finset.univ.filter fun x : Fin T → ℤˣ => Real.exp (η * T) <
      ∑ w, m w * Real.exp ((β - h₀) * stockProfit c (mixStrategy (maxDepth c β) w x) x +
        drift c (β - h₀) x)) ∪
    (Finset.univ.filter fun x : Fin T → ℤˣ => Real.exp (η * T) <
      ∑ w, m w * Real.exp ((β + h₀) * stockProfit c (mixStrategy (maxDepth c β) w x) x +
        drift c (β + h₀) x))), hm0, hm1, hstr, ?_, ?_⟩
  · have u1 := Finset.card_union_le
      ((Finset.univ.filter fun x : Fin T → ℤˣ => η * T < |drift c β x + T * psi c β|) ∪
        (Finset.univ.filter fun x : Fin T → ℤˣ =>
          η * T < |drift c (β - h₀) x + T * psi c (β - h₀)|) ∪
        (Finset.univ.filter fun x : Fin T → ℤˣ =>
          η * T < |drift c (β + h₀) x + T * psi c (β + h₀)|))
      ((Finset.univ.filter fun x : Fin T → ℤˣ => Real.exp (η * T) <
        ∑ w, m w * Real.exp ((β - h₀) * stockProfit c (mixStrategy (maxDepth c β) w x) x +
          drift c (β - h₀) x)) ∪
        (Finset.univ.filter fun x : Fin T → ℤˣ => Real.exp (η * T) <
          ∑ w, m w * Real.exp ((β + h₀) * stockProfit c (mixStrategy (maxDepth c β) w x) x +
            drift c (β + h₀) x)))
    have u2 := u1.trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add_left (Finset.card_union_le _ _) _)) (Finset.card_union_le _ _))
    have u3 := (Nat.cast_le (α := ℝ)).2 u2
    push_cast at u3
    linarith
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hx
    obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4, x5⟩ := hx
    replace x1 := (abs_le.1 x1).2
    replace x2 := (abs_le.1 x2).1
    replace x3 := (abs_le.1 x3).1
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    set p : ℤˣ × (Fin T → Bool × Bool) → ℝ := fun w =>
      stockProfit c (mixStrategy (maxDepth c β) w x) x with hp
    set A : ℝ := ∑ w, m w * (if T * (psiSlope c β - ε₁) ≤ p w then 1 else 0) with hA
    -- the moment at `β`
    have y1 : Real.exp (T * psi c β - η * T - C) ≤ ∑ w, m w * Real.exp (β * p w) := by
      have h1 := hmix x
      have h2 : ∀ w, m w * Real.exp (β * p w + gainSum c β (maxDepth c β) 0 (extend x) T + C) =
          Real.exp (drift c β x + C) * (m w * Real.exp (β * p w)) := fun w => by
        rw [show β * p w + gainSum c β (maxDepth c β) 0 (extend x) T + C =
          (drift c β x + C) + β * p w by unfold drift; ring, Real.exp_add]
        ring
      have h3 : 1 ≤ Real.exp (drift c β x + C) * ∑ w, m w * Real.exp (β * p w) := by
        rw [Finset.mul_sum]
        refine h1.trans_eq (Finset.sum_congr rfl fun w _ => h2 w)
      have h4 : 0 ≤ ∑ w, m w * Real.exp (β * p w) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (hm0 w) (Real.exp_pos _).le
      have h5 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (show drift c β x + C ≤ -(T * psi c β - η * T - C) by linarith)) h4
      have h6 := mul_le_mul_of_nonneg_left (h3.trans h5) (Real.exp_pos (T * psi c β - η * T - C)).le
      rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h6
      exact h6
    -- the moments at the two nearby parameters
    have y2 : ∑ w, m w * Real.exp ((β - h₀) * p w) ≤
        Real.exp (T * psi c (β - h₀) + 2 * (η * T)) := by
      have h2 : ∀ w, m w * Real.exp ((β - h₀) * p w) =
          Real.exp (-drift c (β - h₀) x) * (m w * Real.exp ((β - h₀) * p w +
            drift c (β - h₀) x)) := fun w => by
        rw [Real.exp_add, Real.exp_neg]
        field_simp
      simp only [h2]
      rw [← Finset.mul_sum]
      calc _ ≤ Real.exp (T * psi c (β - h₀) + η * T) * Real.exp (η * T) :=
            mul_le_mul (Real.exp_le_exp.2 (by linarith)) x4 (Finset.sum_nonneg fun w _ =>
              mul_nonneg (hm0 w) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have y3 : ∑ w, m w * Real.exp ((β + h₀) * p w) ≤
        Real.exp (T * psi c (β + h₀) + 2 * (η * T)) := by
      have h2 : ∀ w, m w * Real.exp ((β + h₀) * p w) =
          Real.exp (-drift c (β + h₀) x) * (m w * Real.exp ((β + h₀) * p w +
            drift c (β + h₀) x)) := fun w => by
        rw [Real.exp_add, Real.exp_neg]
        field_simp
      simp only [h2]
      rw [← Finset.mul_sum]
      calc _ ≤ Real.exp (T * psi c (β + h₀) + η * T) * Real.exp (η * T) :=
            mul_le_mul (Real.exp_le_exp.2 (by linarith)) x5 (Finset.sum_nonneg fun w _ =>
              mul_nonneg (hm0 w) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have y4 : ∑ w, m w * Real.exp (β * p w) ≤
        A * Real.exp (β * (T * (psiSlope c β + ε₁))) +
          Real.exp (h₀ * (T * (psiSlope c β - ε₁))) * ∑ w, m w * Real.exp ((β - h₀) * p w) +
          Real.exp (-(h₀ * (T * (psiSlope c β + ε₁)))) *
            ∑ w, m w * Real.exp ((β + h₀) * p w) := by
      rw [hA, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (exp_split (a := T * (psiSlope c β - ε₁))
        (b := T * (psiSlope c β + ε₁)) (p := p w) hβ hh) (hm0 w)
      refine h1.trans_eq ?_
      rw [Real.exp_add, sub_eq_add_neg ((β + h₀) * p w), Real.exp_add]
      ring
    have z1 : Real.exp (h₀ * (T * (psiSlope c β - ε₁))) *
        ∑ w, m w * Real.exp ((β - h₀) * p w) ≤ Real.exp (T * psi c β - 6 * (η * T)) := by
      refine (mul_le_mul_of_nonneg_left y2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left t1 hT0
      have := mul_le_mul_of_nonneg_left hη1 hT0
      linarith
    have z2 : Real.exp (-(h₀ * (T * (psiSlope c β + ε₁)))) *
        ∑ w, m w * Real.exp ((β + h₀) * p w) ≤ Real.exp (T * psi c β - 6 * (η * T)) := by
      refine (mul_le_mul_of_nonneg_left y3 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left t2 hT0
      have := mul_le_mul_of_nonneg_left hη1 hT0
      linarith
    have hηT : 0 ≤ η * T := by positivity
    have z3 : 3 * Real.exp (T * psi c β - 2 * (η * T)) ≤ Real.exp (T * psi c β - η * T - C) := by
      have h1 := mul_le_mul_of_nonneg_left a6 (Real.exp_pos (T * psi c β - 2 * (η * T) - C)).le
      rw [← Real.exp_add, mul_left_comm, ← Real.exp_add] at h1
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
      · congr 2; ring
      · congr 1; ring
    have z4 : Real.exp (T * psi c β - 6 * (η * T)) ≤ Real.exp (T * psi c β - 2 * (η * T)) :=
      Real.exp_le_exp.2 (by linarith)
    have z5 : Real.exp (T * psi c β - 2 * (η * T)) ≤
        A * Real.exp (β * (T * (psiSlope c β + ε₁))) := by linarith
    have z6 : Real.exp (-(T * (β * psiSlope c β - psi c β + ε))) ≤ A := by
      have h1 := mul_le_mul_of_nonneg_right z5
        (Real.exp_pos (-(β * (T * (psiSlope c β + ε₁))))).le
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
      refine le_trans (Real.exp_le_exp.2 ?_) h1
      have h2 := mul_le_mul_of_nonneg_left hη2 hT0
      rw [← hε₁e]
      linarith
    refine z6.trans (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hm0 w))
    have h1 : T * (psiSlope c β - ε) ≤ T * (psiSlope c β - ε₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hT0
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h1.trans h2) h3
    · exact zero_le_one
    · exact le_rfl

end CausalTradingFairSubmarkets
