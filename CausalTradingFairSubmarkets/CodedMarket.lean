/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Uniform
public import CausalTradingFairSubmarkets.RandomMatrix
public import CausalTradingFairSubmarkets.Blocks
public import CausalTradingFairSubmarkets.Code
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coded market

The market of Section 7 of the written proof. In every block of `b` ticks stock `i` follows the path
numbered by an index with `a i` bits and a rank with `b - a i` bits. The ranks and
the indices of block `0` are independent fair bits. The indices of every later block are the image
under a matrix of the ranks of the block before.
This file defines the market, proves that it is fair when the matrix has the rank property of
`exists_matrix` (`isFair_market`), and bounds its entropy deficit from above (`deficit_market_le`).
The trader is in `Trader.lean`.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- The indices of all stocks in one block. -/
abbrev Idx {n : ℕ} (a : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (a i) → ZMod 2

/-- The ranks of all stocks in one block. -/
abbrev Rnk {n : ℕ} (b : ℕ) (a : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (b - a i) → ZMod 2

/-- The random bits: the indices of block `0` and the ranks of the blocks `0, …, N`. -/
abbrev Seed {n : ℕ} (b : ℕ) (a : Fin n → ℕ) (N : ℕ) : Type := Idx a × (Fin (N + 1) → Rnk b a)

/-- A numbering of the tick paths of a block by pairs of an index and a rank, for every stock. -/
abbrev Coding {n : ℕ} (b : ℕ) (a : Fin n → ℕ) : Type :=
  ∀ i : Fin n, (Fin (a i) → ZMod 2) × (Fin (b - a i) → ZMod 2) ≃ (Fin b → ℤˣ)

section

variable {n b : ℕ} {a : Fin n → ℕ}

/-- The indices of the next block: the matrix `M` applied to the ranks `u`. -/
def nextIdx (M : RowIdx a → ColIdx b a → ZMod 2) : Rnk b a →+ Idx a where
  toFun u i r := ∑ c : ColIdx b a, M ⟨i, r⟩ c * u c.1 c.2
  map_zero' := by funext i r; simp
  map_add' u v := by funext i r; simp [mul_add, Finset.sum_add_distrib]

/-- The ranks of block `j`, and `0` after block `N`. -/
def rankAt {N : ℕ} (w : Seed b a N) (j : ℕ) : Rnk b a := if h : j < N + 1 then w.2 ⟨j, h⟩ else 0

/-- The indices of block `j`. -/
def idxAt {N : ℕ} (M : RowIdx a → ColIdx b a → ZMod 2) (w : Seed b a N) : ℕ → Idx a
  | 0 => w.1
  | j + 1 => nextIdx M (rankAt w j)

/-- The tick paths over `T` ticks produced by the random bits `w`. -/
def ticks (hb : 0 < b) (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2) (T : ℕ)
    (w : Seed b a (T / b)) : Path n T :=
  fun i t => e i (idxAt M w (t / b) i, rankAt w (t / b) i) ⟨t % b, Nat.mod_lt _ hb⟩

/-- The law of the coded market. -/
noncomputable def market (hb : 0 < b) (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2)
    (T : ℕ) : PMF (Path n T) :=
  (uniformOn (Seed b a (T / b))).map (ticks hb e M T)

/-- The index and the rank of every stock of `S` in every block, as a homomorphism. -/
def codes (M : RowIdx a → ColIdx b a → ZMod 2) (N : ℕ) (S : Finset (Fin n)) :
    Seed b a N →+ (Fin (N + 1) → ∀ i : S, (Fin (a i) → ZMod 2) × (Fin (b - a i) → ZMod 2)) where
  toFun w j i := (idxAt M w j i, rankAt w j i)
  map_zero' := by
    funext j i
    have h1 : ∀ m, rankAt (0 : Seed b a N) m = 0 := fun m => by
      unfold rankAt; split_ifs <;> rfl
    have h2 : ∀ m, idxAt M (0 : Seed b a N) m = 0 := fun m => by
      cases m with
      | zero => rfl
      | succ m => rw [idxAt, h1, map_zero]
    rw [h1, h2]; rfl
  map_add' w w' := by
    funext j i
    have h1 : ∀ m, rankAt (w + w') m = rankAt w m + rankAt w' m := fun m => by
      unfold rankAt; split_ifs
      · rfl
      · simp
    have h2 : ∀ m, idxAt M (w + w') m = idxAt M w m + idxAt M w' m := fun m => by
      cases m with
      | zero => rfl
      | succ m => rw [idxAt, h1, map_add]; rfl
    rw [h1, h2]; rfl

/-- The step "This is the claim" in the fairness proof of Section 7: the indices and ranks of the
stocks in `S` can take every value. -/
theorem codes_surjective {M : RowIdx a → ColIdx b a → ZMod 2} {S : Finset (Fin n)}
    (hM : ∀ v : RowIdx a → ZMod 2, (∀ r, r.1 ∉ S → v r = 0) →
      (∀ c, c.1 ∉ S → ∑ r, v r * M r c = 0) → v = 0) (N : ℕ) :
    Function.Surjective (codes M N S) := by
  classical
  intro y
  -- the prescribed values, extended by zero outside `S` and after the last block
  let idx : ℕ → Idx a := fun j i =>
    if h : j < N + 1 ∧ i ∈ S then (y ⟨j, h.1⟩ ⟨i, h.2⟩).1 else 0
  let rk : ℕ → Rnk b a := fun j i =>
    if h : j < N + 1 ∧ i ∈ S then (y ⟨j, h.1⟩ ⟨i, h.2⟩).2 else 0
  have hsol : ∀ j : ℕ, ∃ u : Rnk b a, (∀ i ∈ S, u i = rk j i) ∧
      ∀ i ∈ S, nextIdx M u i = idx (j + 1) i := by
    intro j
    obtain ⟨u, hu0, hu⟩ := exists_preimage hM
      (fun r => (idx (j + 1) - nextIdx M (rk j)) r.1 r.2)
    refine ⟨rk j + fun i r => u ⟨i, r⟩, fun i hi => ?_, fun i hi => ?_⟩
    · funext r
      simp [hu0 ⟨i, r⟩ hi]
    · rw [map_add]
      funext r
      have h1 := hu ⟨i, r⟩ hi
      have h2 : nextIdx M (fun i r => u ⟨i, r⟩) i r = ∑ c, M ⟨i, r⟩ c * u c := rfl
      simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
      rw [h2, h1]
      ring
  choose u hu1 hu2 using hsol
  refine ⟨(idx 0, fun j => u j), ?_⟩
  funext j i
  have hr : ∀ m : ℕ, m < N + 1 → rankAt ((idx 0, fun j => u j) : Seed b a N) m = u m := by
    intro m hm
    simp [rankAt, hm]
  have hi := i.2
  change (idxAt M ((idx 0, fun j => u j) : Seed b a N) j i,
    rankAt ((idx 0, fun j => u j) : Seed b a N) j i) = y j i
  rw [hr j j.2, hu1 j i hi]
  have h3 : idxAt M ((idx 0, fun j => u j) : Seed b a N) j i = idx j i := by
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ m =>
      change nextIdx M (rankAt _ m) i = _
      rw [hr m (by omega), hu2 m i hi]
  rw [h3]
  have hj := j.2
  simp only [idx, rk, hj, hi, and_self, dite_true]

/-- Fairness of the coded market. -/
theorem isFair_market (hb : 0 < b) (e : Coding b a) {M : RowIdx a → ColIdx b a → ZMod 2}
    {K : Finset (Finset (Fin n))}
    (hM : ∀ S ∈ K, ∀ v : RowIdx a → ZMod 2, (∀ r, r.1 ∉ S → v r = 0) →
      (∀ c, c.1 ∉ S → ∑ r, v r * M r c = 0) → v = 0) (T : ℕ) :
    IsFair K (market hb e M T) := by
  classical
  rw [isFair_iff]
  intro S hS
  let E : (Fin (T / b + 1) → ∀ i : S, (Fin (a i) → ZMod 2) × (Fin (b - a i) → ZMod 2)) ≃
      (Fin (T / b + 1) → S → Fin b → ℤˣ) :=
    Equiv.piCongrRight fun _ => Equiv.piCongrRight fun i => e i
  have hdiv : ∀ t : Fin T, (t : ℕ) / b < T / b + 1 := fun t =>
    Nat.lt_succ_of_le (Nat.div_le_div_right t.2.le)
  let cut : (Fin (T / b + 1) → S → Fin b → ℤˣ) →* (S → Fin T → ℤˣ) :=
    { toFun := fun y i t => y ⟨t / b, hdiv t⟩ i ⟨t % b, Nat.mod_lt _ hb⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hcut : Function.Surjective cut := by
    intro z
    refine ⟨fun j i r => extend (z i) (j * b + r), ?_⟩
    funext i t
    change extend (z i) ((t : ℕ) / b * b + (t : ℕ) % b) = z i t
    rw [Nat.div_add_mod' (t : ℕ) b, extend_coe]
  have h1 := uniformOn_map_addHom (codes M (T / b) S) (codes_surjective (hM S hS) (T / b))
  have h2 := uniformOn_map_equiv E
  have h3 := uniformOn_map_hom cut hcut
  rw [← h3, ← h2, ← h1, market, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### The entropy deficit -/

/-- The bits that the complete blocks determine. -/
def firstBits (N : ℕ) : Seed b a N →+ Idx a × (Fin N → Rnk b a) where
  toFun w := (w.1, fun j => w.2 j.castSucc)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem idx_rank_eq (hb : 0 < b) (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2) {T : ℕ}
    (w : Seed b a (T / b)) {j : ℕ} (hj : j < T / b) (i : Fin n) :
    (fun r : Fin b => extend (ticks hb e M T w i) (j * b + r)) =
      e i (idxAt M w j i, rankAt w j i) := by
  funext r
  have h1 : (j + 1) * b ≤ T := (Nat.mul_le_mul_right b hj).trans (Nat.div_mul_le_self T b)
  have h2 : j * b + r < T := by have := r.2; rw [add_mul] at h1; omega
  have h3 : (j * b + r) / b = j := by
    rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt r.2, add_zero]
  have h4 : (j * b + r) % b = r := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  simp only [extend, h2, dite_true, ticks, h3, h4]

/-- The entropy count (7.3) of the written proof, as an upper bound for the deficit. -/
theorem deficit_market_le (hb : 0 < b) (ha : ∀ i, a i ≤ b) (e : Coding b a)
    (M : RowIdx a → ColIdx b a → ZMod 2) {T : ℕ} (hT : b ≤ T) :
    deficit (market hb e M T) ≤ n * b + (T / b : ℕ) * ∑ i, (a i : ℝ) := by
  classical
  have hN : 0 < T / b := Nat.div_pos hT hb
  have hsurj : Function.Surjective (firstBits (b := b) (a := a) (T / b)) := by
    rintro ⟨w, u⟩
    refine ⟨(w, fun j => if h : (j : ℕ) < T / b then u ⟨j, h⟩ else 0), ?_⟩
    refine Prod.ext rfl ?_
    funext j
    change (if h : ((j.castSucc : Fin (T / b + 1)) : ℕ) < T / b then u ⟨_, h⟩ else 0) = u j
    simp
  have hdet : ∀ w w' : Seed b a (T / b), ticks hb e M T w = ticks hb e M T w' →
      firstBits (T / b) w = firstBits (T / b) w' := by
    intro w w' h
    have h1 : ∀ j < T / b, ∀ i, (idxAt M w j i, rankAt w j i) =
        (idxAt M w' j i, rankAt w' j i) := fun j hj i => by
      refine (e i).injective ?_
      rw [← idx_rank_eq hb e M w hj i, ← idx_rank_eq hb e M w' hj i, h]
    refine Prod.ext ?_ ?_
    · funext i
      exact congrArg Prod.fst (h1 0 hN i)
    · funext j i
      have h2 := congrArg Prod.snd (h1 j j.2 i)
      have hj : (j : ℕ) < T / b + 1 := j.2.trans (Nat.lt_succ_self _)
      change w.2 ⟨j, hj⟩ i = w'.2 ⟨j, hj⟩ i
      simpa only [rankAt, hj, dite_true] using h2
  have hcard : Fintype.card (Idx a × (Fin (T / b) → Rnk b a)) =
      2 ^ (∑ i, a i + T / b * ∑ i, (b - a i)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card,
      Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Finset.sum_const,
      smul_eq_mul, pow_add]
  have h1 := deficit_le_of_prob_le (market hb e M T) (∑ i, a i + T / b * ∑ i, (b - a i))
    fun x => by
      have h2 := map_apply_le (ticks hb e M T) (firstBits (T / b))
        (uniformOn_map_addHom _ hsurj) hdet x
      rw [hcard] at h2
      have h3 := ENNReal.toReal_mono (by simp) h2
      simpa [market] using h3
  refine h1.trans ?_
  have h4 : ((∑ i, (b - a i) : ℕ) : ℝ) = n * b - ∑ i, (a i : ℝ) := by
    push_cast [Nat.cast_sub (ha _)]
    simp
  have h5 : (T : ℝ) ≤ (T / b : ℕ) * b + b := by
    have h6 := Nat.lt_div_mul_add hb (a := T)
    exact_mod_cast h6.le
  have h7 : (0 : ℝ) ≤ ∑ i, (a i : ℝ) := by positivity
  have h8 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
  push_cast at h4 ⊢
  rw [h4]
  linarith

end

end CausalTradingFairSubmarkets
