/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Mixture
public import CausalTradingFairSubmarkets.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The optimal market for one stock

A relative position is held through each cycle. At the end of a cycle a coin decides whether a
relative position `1` is switched to `-1`. The initial position and the coins form an auxiliary
variable `ω` that determines a causal trader. This file proves that the likelihood ratios of the
ticks, averaged over `ω`, are identically `1` (`sum_mixture`), and that the sum of the scores
over the first `m` ticks equals `β` times a net gain, plus the constants of the cycles, plus the final
potential minus the initial potential (`scoreSum_eq`). The net gain is the sum of position times tick
minus the cost of the switches after each of the `m` ticks, the last one included. It leaves out the
opening trade from `0` and the closing trade to `0`. In `Strategy.lean` the two facts give
`mixture_lower`, which replaces Lemma 5 of the written proof.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- The relative position after the tick `u` in the state `z`, when the coins are `a`. The label `U`
keeps the relative position and `D` reverses it. Then a relative position `1` is switched to `-1` if
the coin of that label shows `true`. -/
def nextRel (M : ℕ) (z : ℤˣ × ℤ) (o u : ℤˣ) (a : Bool × Bool) : ℤˣ :=
  if z.2 - ((z.1 * u : ℤˣ) : ℤ) = -1 then (if o = 1 ∧ a.1 = true then -1 else o)
  else if z.2 - ((z.1 * u : ℤˣ) : ℤ) = M then (if -o = 1 ∧ a.2 = true then -1 else -o)
  else o

/-- The relative position before tick `t + 1`, for the initial relative position `o`. -/
def relAt (M : ℕ) (x : ℕ → ℤˣ) (o : ℤˣ) (a : ℕ → Bool × Bool) : ℕ → ℤˣ
  | 0 => o
  | t + 1 => nextRel M (stateAt M 0 x t) (relAt M x o a t) (x t) (a t)

/-- The position before tick `t + 1`: orientation times relative position. -/
def posAt (M : ℕ) (x : ℕ → ℤˣ) (o : ℤˣ) (a : ℕ → Bool × Bool) (t : ℕ) : ℤˣ :=
  (stateAt M 0 x t).1 * relAt M x o a t

/-- The probability weight of one pair of coins. -/
noncomputable def coinWt (c β : ℝ) (M : ℕ) (a : Bool × Bool) : ℝ :=
  (if a.1 = true then switchU c β M else 1 - switchU c β M) *
    (if a.2 = true then switchD c β M else 1 - switchD c β M)

/-- The coins `a`, extended after the horizon. -/
def extendCoins {T : ℕ} (a : Fin T → Bool × Bool) (t : ℕ) : Bool × Bool :=
  if h : t < T then a ⟨t, h⟩ else (false, false)

theorem relAt_congr (M : ℕ) (o : ℤˣ) {x y : ℕ → ℤˣ} {a b : ℕ → Bool × Bool} {t : ℕ}
    (h : ∀ s < t, x s = y s) (h' : ∀ s < t, a s = b s) : relAt M x o a t = relAt M y o b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [relAt, relAt, ih (fun s hs => h s (hs.trans t.lt_succ_self))
      (fun s hs => h' s (hs.trans t.lt_succ_self)), h t t.lt_succ_self, h' t t.lt_succ_self,
      stateAt_congr M 0 fun s hs => h s (hs.trans t.lt_succ_self)]

theorem coinWt_sum (c β : ℝ) (M : ℕ) : ∑ a : Bool × Bool, coinWt c β M a = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, ite_true, Bool.false_eq_true, ite_false]
  ring

section

variable {c β : ℝ} {M : ℕ}

/-- One step of the induction in Section 4 of the written proof. The weights `ν G_1(d)` and
`(1 - ν) G_{-1}(d)` of the two relative positions are preserved by a tick and by the coins. -/
theorem mixture_step (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) {z : ℤˣ × ℤ}
    (h0 : 0 ≤ z.2) (h1 : z.2 + 1 ≤ M) (u o : ℤˣ) :
    ∑ o' : ℤˣ, wt c β M o' * potG c β M ((o' : ℤ) : ℝ) z.2 *
        (Real.exp (score c β M z (((z.1 * o' : ℤˣ) : ℤ) : ℝ) u) *
          ∑ a : Bool × Bool, coinWt c β M a * (if nextRel M z o' u a = o then 1 else 0)) =
      wt c β M o * potG c β M ((o : ℤ) : ℝ) (step M z u).2 := by
  have e1 : ∀ o' : ℤˣ, wt c β M o' * potG c β M ((o' : ℤ) : ℝ) z.2 *
      (Real.exp (score c β M z (((z.1 * o' : ℤˣ) : ℤ) : ℝ) u) *
        ∑ a : Bool × Bool, coinWt c β M a * (if nextRel M z o' u a = o then 1 else 0)) =
      wt c β M o' * potG c β M ((o' : ℤ) : ℝ) ((z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) : ℝ) *
        ∑ a : Bool × Bool, coinWt c β M a * (if nextRel M z o' u a = o then 1 else 0) := by
    intro o'
    rw [← potG_mul_exp_score hβ hM hM0 h0 h1 o' u]; ring
  simp only [e1]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  rw [huniv, Finset.sum_pair (by decide)]
  have hmix := fun d => mix_eq_one hβ hM hM0 hf hg d
  obtain ⟨n0, n1⟩ := nu_mem hβ hM hM0 hf hg
  have g1 := one_le_potG_bot hβ hM hM0 hg
  have g2 := nu_le_top hβ hM hM0 hf hg
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hne' : (1 : ℤˣ) ≠ -1 := by decide
  have z1 := potG_zero hβ hM hM0 (o := 1) (Or.inl rfl)
  have z2 := potG_zero hβ hM hM0 (o := -1) (Or.inr rfl)
  have eU : nu c β M * potG c β M 1 (-1) * (1 - switchU c β M) = nu c β M := by
    have : potG c β M 1 (-1) ≠ 0 := by linarith
    unfold switchU; field_simp; ring
  have eD : (1 - nu c β M) * potG c β M (-1) M * (1 - switchD c β M) = nu c β M := by
    have h2 : (1 - nu c β M) * potG c β M (-1) M ≠ 0 := (n0.trans_le g2).ne'
    unfold switchD
    rw [sub_sub_cancel, mul_div_cancel₀ _ h2]
  have hMz : ((M : ℤ) : ℝ) = M := by push_cast; rfl
  have hMn : (M : ℤ) ≠ -1 := by omega
  rcases Int.units_eq_one_or o with rfl | rfl <;>
  by_cases h2 : z.2 - ((z.1 * u : ℤˣ) : ℤ) = -1
  · have m1 := hmix (-1)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, nextRel, step, wt, h2, ite_true,
      Bool.false_eq_true, ite_false, and_true, and_false, hne, neg_neg, Units.val_one,
      Units.val_neg, Int.cast_neg, Int.cast_one, Int.cast_zero, z1]
    linear_combination eU
  · by_cases h3 : z.2 - ((z.1 * u : ℤˣ) : ℤ) = M
    · have m1 := hmix M
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, nextRel, step, wt, h3, hMn,
        ite_true, Bool.false_eq_true, ite_false, and_true, and_false, hne, neg_neg, Units.val_one,
        Units.val_neg, Int.cast_neg, Int.cast_one, Int.cast_zero, z1, hMz]
      linear_combination eD
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, nextRel, step, wt, h2, h3,
        ite_true, Bool.false_eq_true, ite_false, hne, Units.val_one,
        Units.val_neg, Int.cast_neg, Int.cast_one]
      ring
  · have m1 := hmix (-1)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, nextRel, step, wt, h2, ite_true,
      Bool.false_eq_true, ite_false, and_true, and_false, hne, hne', neg_neg, Units.val_one,
      Units.val_neg, Int.cast_neg, Int.cast_one, Int.cast_zero, z2]
    linear_combination m1 - eU
  · by_cases h3 : z.2 - ((z.1 * u : ℤˣ) : ℤ) = M
    · have m1 := hmix M
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, nextRel, step, wt, h3, hMn,
        ite_true, Bool.false_eq_true, ite_false, and_true, and_false, hne, hne', neg_neg,
        Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one, Int.cast_zero, z2, hMz]
      linear_combination m1 - eD
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, coinWt, nextRel, step, wt, h2, h3,
        ite_true, Bool.false_eq_true, ite_false, hne, hne', Units.val_one,
        Units.val_neg, Int.cast_neg, Int.cast_one]
      ring

/-- The total score of the position path of `(o, a)` during the first `m` ticks. -/
noncomputable def scoreSum (c β : ℝ) (M : ℕ) (x : ℕ → ℤˣ) (o : ℤˣ) (a : ℕ → Bool × Bool)
    (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, score c β M (stateAt M 0 x t) (((posAt M x o a t : ℤˣ) : ℤ) : ℝ) (x t)

/-- The uniformity of the ticks in Section 4 of the written proof, in the form of an identity for
every tick path `x`. -/
theorem sum_mixture_rel (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) (x : ℕ → ℤˣ)
    {T m : ℕ} (hm : m ≤ T) (o : ℤˣ) :
    ∑ o₀ : ℤˣ, wt c β M o₀ * ∑ a : Fin T → Bool × Bool, (∏ s, coinWt c β M (a s)) *
        (Real.exp (scoreSum c β M x o₀ (extendCoins a) m) *
          (if relAt M x o₀ (extendCoins a) m = o then 1 else 0)) =
      wt c β M o * potG c β M ((o : ℤ) : ℝ) (stateAt M 0 x m).2 := by
  induction m generalizing o with
  | zero =>
    have h1 := potG_zero hβ hM hM0 (unit_cases o)
    have h2 : ∀ (o₀ : ℤˣ) (a : Fin T → Bool × Bool),
        Real.exp (scoreSum c β M x o₀ (extendCoins a) 0) *
          (if relAt M x o₀ (extendCoins a) 0 = o then (1 : ℝ) else 0) =
            if o₀ = o then 1 else 0 := fun o₀ a => by
      have e : relAt M x o₀ (extendCoins a) 0 = o₀ := rfl
      rw [e, scoreSum, Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul]
    have h3 : ((stateAt M 0 x 0).2 : ℝ) = 0 := by simp [stateAt]
    simp only [h2, ← Finset.sum_mul]
    rw [sum_prod_weights (J := Fin T) (coinWt c β M) (coinWt_sum c β M), h3, h1]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ o, ite_eq_left (Finset.mem_univ o)]
  | succ m ih =>
    have hmT : m < T := hm
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 le_rfl (by exact_mod_cast hM0) x m
    have hcong : ∀ (a : Fin T → Bool × Bool) (b : Bool × Bool), ∀ s < m,
        extendCoins (Function.update a ⟨m, hmT⟩ b) s = extendCoins a s := fun a b s hs => by
      have hsT : s < T := hs.trans hmT
      simp only [extendCoins, hsT, dite_true]
      exact Function.update_of_ne (fun h => hs.ne (Fin.mk.inj h)) _ _
    have hrel : ∀ (o₀ : ℤˣ) (a : Fin T → Bool × Bool) (b : Bool × Bool), ∀ s ≤ m,
        relAt M x o₀ (extendCoins (Function.update a ⟨m, hmT⟩ b)) s =
          relAt M x o₀ (extendCoins a) s := fun o₀ a b s hs =>
      relAt_congr M o₀ (fun _ _ => rfl) fun r hr => hcong a b r (hr.trans_le hs)
    have hsc : ∀ (o₀ : ℤˣ) (a : Fin T → Bool × Bool) (b : Bool × Bool),
        scoreSum c β M x o₀ (extendCoins (Function.update a ⟨m, hmT⟩ b)) m =
          scoreSum c β M x o₀ (extendCoins a) m := fun o₀ a b =>
      Finset.sum_congr rfl fun s hs => by
        rw [posAt, posAt, hrel o₀ a b s (Finset.mem_range.1 hs).le]
    set z := stateAt M 0 x m with hz
    set K : ℤˣ → ℝ := fun o' => Real.exp (score c β M z (((z.1 * o' : ℤˣ) : ℤ) : ℝ) (x m)) *
      ∑ b : Bool × Bool, coinWt c β M b * (if nextRel M z o' (x m) b = o then 1 else 0) with hK
    have hinner : ∀ o₀ : ℤˣ, ∑ a : Fin T → Bool × Bool, (∏ s, coinWt c β M (a s)) *
        (Real.exp (scoreSum c β M x o₀ (extendCoins a) (m + 1)) *
          (if relAt M x o₀ (extendCoins a) (m + 1) = o then 1 else 0)) =
        ∑ o' : ℤˣ, (∑ a : Fin T → Bool × Bool, (∏ s, coinWt c β M (a s)) *
          (Real.exp (scoreSum c β M x o₀ (extendCoins a) m) *
            (if relAt M x o₀ (extendCoins a) m = o' then 1 else 0))) * K o' := by
      intro o₀
      have h1 := sum_update_avg (J := Fin T) (coinWt c β M) (coinWt_sum c β M) ⟨m, hmT⟩
        (fun a b => Real.exp (scoreSum c β M x o₀ (extendCoins a) m) *
          Real.exp (score c β M z (((z.1 * relAt M x o₀ (extendCoins a) m : ℤˣ) : ℤ) : ℝ) (x m)) *
            (if nextRel M z (relAt M x o₀ (extendCoins a) m) (x m) b = o then 1 else 0))
        (fun a b b' => by rw [hsc, hrel o₀ a b' m le_rfl])
      have h2 : ∀ a : Fin T → Bool × Bool,
          Real.exp (scoreSum c β M x o₀ (extendCoins a) (m + 1)) *
            (if relAt M x o₀ (extendCoins a) (m + 1) = o then (1 : ℝ) else 0) =
          Real.exp (scoreSum c β M x o₀ (extendCoins a) m) *
            Real.exp (score c β M z (((z.1 * relAt M x o₀ (extendCoins a) m : ℤˣ) : ℤ) : ℝ) (x m)) *
              (if nextRel M z (relAt M x o₀ (extendCoins a) m) (x m) (a ⟨m, hmT⟩) = o
                then 1 else 0) := by
        intro a
        have : extendCoins a m = a ⟨m, hmT⟩ := by simp [extendCoins, hmT]
        rw [scoreSum, Finset.sum_range_succ, Real.exp_add, relAt, this]
        rfl
      simp only [h2]
      rw [h1]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (relAt M x o₀ (extendCoins a) m)]
      · simp only [hK, ite_true, mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      · intro o' _ ho'
        simp [ho'.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 := mixture_step hβ hM hM0 hf hg g0 g1 (x m) o
    rw [stateAt, ← hz, ← h3]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [← ih hmT.le o', Finset.sum_mul]
    exact Finset.sum_congr rfl fun o₀ _ => by rw [mul_assoc]

/-- The mixture of the likelihood ratios is `1` for every tick path. -/
theorem sum_mixture (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) (x : ℕ → ℤˣ)
    (T : ℕ) :
    ∑ o₀ : ℤˣ, wt c β M o₀ * ∑ a : Fin T → Bool × Bool, (∏ s, coinWt c β M (a s)) *
      Real.exp (scoreSum c β M x o₀ (extendCoins a) T) = 1 := by
  have h1 := sum_mixture_rel hβ hM hM0 hf hg x (le_refl T)
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  have h2 : ∑ o : ℤˣ, wt c β M o * potG c β M ((o : ℤ) : ℝ) (stateAt M 0 x T).2 = 1 := by
    rw [huniv, Finset.sum_pair (by decide)]
    have := mix_eq_one hβ hM hM0 hf hg (stateAt M 0 x T).2
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simpa [wt, hne] using this
  rw [← h2]
  simp only [← h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₀ _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _),
    mul_one]

/-- A switch of the position raises the potential by `β` times the trading cost of the switch. This is
why the optimal trader has no loss in `scoreSum_eq`. -/
theorem potL_switch (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (z : ℤˣ × ℤ) (o u : ℤˣ)
    (a : Bool × Bool) :
    potL c β M (((nextRel M z o u a : ℤˣ) : ℤ) : ℝ) (step M z u).2 =
      potL c β M (((step M z u).1 : ℤ) * (((z.1 * o : ℤˣ) : ℤ) : ℝ)) (step M z u).2 +
        β * c * |((((step M z u).1 * nextRel M z o u a : ℤˣ) : ℤ) : ℝ) -
          (((z.1 * o : ℤˣ) : ℤ) : ℝ)| := by
  have hs : (((z.1 : ℤˣ) : ℤ) : ℝ) * (((z.1 : ℤˣ) : ℤ) : ℝ) = 1 := by
    rcases unit_cases z.1 with h | h <;> rw [h] <;> norm_num
  have hs1 : |(((z.1 : ℤˣ) : ℤ) : ℝ)| = 1 := abs_tick _
  have p1 : potL c β M 1 0 = -(β * c) := by
    have := potF_zero hβ hM hM0 (o := 1) (Or.inl rfl)
    simp only [potL, this, Real.log_exp]; ring
  have p2 : potL c β M (-1) 0 = β * c := by
    have := potF_zero hβ hM hM0 (o := -1) (Or.inr rfl)
    simp only [potL, this, Real.log_exp]; ring
  have keep : ∀ s' o' : ℤˣ, s' * o' = z.1 * o → ∀ d : ℝ, potL c β M ((o' : ℤ) : ℝ) d =
      potL c β M ((s' : ℤ) * (((z.1 * o : ℤˣ) : ℤ) : ℝ)) d +
        β * c * |(((s' * o' : ℤˣ) : ℤ) : ℝ) - (((z.1 * o : ℤˣ) : ℤ) : ℝ)| := by
    intro s' o' h d
    have h4 : (((s' : ℤˣ) : ℤ) : ℝ) * (((s' : ℤˣ) : ℤ) : ℝ) = 1 := by
      rcases unit_cases s' with h | h <;> rw [h] <;> norm_num
    rw [← h, sub_self, abs_zero, mul_zero, add_zero]
    push_cast
    rw [← mul_assoc, h4, one_mul]
  have flip : ∀ s' o' : ℤˣ, s' * o' = z.1 * o → o' = 1 → potL c β M (((-1 : ℤˣ) : ℤ) : ℝ) 0 =
      potL c β M ((s' : ℤ) * (((z.1 * o : ℤˣ) : ℤ) : ℝ)) 0 +
        β * c * |(((s' * (-1 : ℤˣ) : ℤˣ) : ℤ) : ℝ) - (((z.1 * o : ℤˣ) : ℤ) : ℝ)| := by
    intro s' o' h h'
    rw [← h, h']
    push_cast
    rcases unit_cases s' with h4 | h4 <;> rw [h4] <;> norm_num [p1, p2] <;> ring
  unfold nextRel step
  split_ifs with h2 h3 h4 h5
  · simpa using flip z.1 o rfl h3.1
  · simpa using keep z.1 o rfl 0
  · simpa using flip (-z.1) (-o) (by simp) h5.1
  · simpa using keep (-z.1) (-o) (by simp) 0
  · exact keep z.1 o rfl _

/-- The computation at the end of Section 4 of the written proof: along the path of the optimal
trader the telescoping sum has no loss. -/
theorem scoreSum_eq (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (x : ℕ → ℤˣ) (o : ℤˣ)
    (a : ℕ → Bool × Bool) (m : ℕ) :
    scoreSum c β M x o a m =
      β * (∑ t ∈ Finset.range m, (((posAt M x o a t : ℤˣ) : ℤ) : ℝ) * ((x t : ℤ) : ℝ) -
        c * ∑ t ∈ Finset.range m, |(((posAt M x o a (t + 1) : ℤˣ) : ℤ) : ℝ) -
          (((posAt M x o a t : ℤˣ) : ℤ) : ℝ)|) + gainSum c β M 0 x m +
        potL c β M (((relAt M x o a m : ℤˣ) : ℤ) : ℝ) (stateAt M 0 x m).2 -
          potL c β M ((o : ℤ) : ℝ) 0 := by
  induction m with
  | zero => simp [scoreSum, gainSum, relAt, stateAt]
  | succ m ih =>
    have h1 := potL_switch hβ hM hM0 (stateAt M 0 x m) (relAt M x o a m) (x m) (a m)
    have hs : ((((stateAt M 0 x m).1 : ℤˣ) : ℤ) : ℝ) * ((((stateAt M 0 x m).1 : ℤˣ) : ℤ) : ℝ) = 1 := by
      rcases unit_cases (stateAt M 0 x m).1 with h | h <;> rw [h] <;> norm_num
    have h2 : (((stateAt M 0 x m).1 : ℤ) : ℝ) * (((posAt M x o a m : ℤˣ) : ℤ) : ℝ) =
        ((relAt M x o a m : ℤ) : ℝ) := by
      rw [posAt]; push_cast; rw [← mul_assoc, hs, one_mul]
    have h3 : score c β M (stateAt M 0 x m) (((posAt M x o a m : ℤˣ) : ℤ) : ℝ) (x m) =
        β * (((posAt M x o a m : ℤˣ) : ℤ) : ℝ) * ((x m : ℤ) : ℝ) +
          gain c β M (stateAt M 0 x m) (x m) +
          potL c β M (((step M (stateAt M 0 x m) (x m)).1 : ℤ) *
            (((posAt M x o a m : ℤˣ) : ℤ) : ℝ)) (step M (stateAt M 0 x m) (x m)).2 -
          potL c β M ((relAt M x o a m : ℤ) : ℝ) (stateAt M 0 x m).2 := by
      rw [score, h2]
    have h4 : potL c β M (((relAt M x o a (m + 1) : ℤˣ) : ℤ) : ℝ) (stateAt M 0 x (m + 1)).2 =
        potL c β M (((step M (stateAt M 0 x m) (x m)).1 : ℤ) *
          (((posAt M x o a m : ℤˣ) : ℤ) : ℝ)) (step M (stateAt M 0 x m) (x m)).2 +
            β * c * |(((posAt M x o a (m + 1) : ℤˣ) : ℤ) : ℝ) -
              (((posAt M x o a m : ℤˣ) : ℤ) : ℝ)| := h1
    rw [h4]
    unfold scoreSum gainSum at ih ⊢
    rw [Finset.sum_range_succ, ih, h3]
    simp only [Finset.sum_range_succ]
    ring

end

end CausalTradingFairSubmarkets
