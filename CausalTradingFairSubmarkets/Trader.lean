/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.CodedMarket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trader of the coded market

At the start of a block the trader decodes the ranks of all stocks from the block before, computes
the indices of the current block, and plays the strategy of that index in every stock. The trader is
flat in block `0` and in the incomplete last block. For nonnegative costs, if every row of
the coded law is uniform, the expected profit is at least the number of complete blocks after the
first times the sum over the stocks of the mean profit of the code over all `2 ^ b` paths of a block
(`expect_trader_ge`).
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- Block `j` of a tick path, with blocks of length `b`. -/
def blk {T : ℕ} (x : Fin T → ℤˣ) (b j : ℕ) : Fin b → ℤˣ := fun r => extend x (j * b + r)

/-- The average of a function of one complete block under fair ticks. -/
theorem sum_blk {T b j : ℕ} (hj : j < T / b) (F : (Fin b → ℤˣ) → ℝ) :
    (∑ y : Fin T → ℤˣ, F (blk y b j)) / 2 ^ T = (∑ z, F z) / 2 ^ b := by
  have h1 : (j + 1) * b ≤ T := (Nat.mul_le_mul_right b hj).trans (Nat.div_mul_le_self T b)
  have hT : ∀ r : Fin b, j * b + r < T := fun r => by
    have := r.2; rw [add_mul] at h1; omega
  let f : (Fin T → ℤˣ) →* (Fin b → ℤˣ) :=
    { toFun := fun y r => y ⟨j * b + r, hT r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro z
    refine ⟨fun t => extend z (t - j * b), ?_⟩
    funext r
    change extend z (j * b + r - j * b) = z r
    rw [Nat.add_sub_cancel_left, extend_coe]
  have he : ∀ y, f y = blk y b j := fun y => by
    funext r
    simp only [blk, extend, hT r, dite_true]
    rfl
  have h2 := sum_map_mul (uniformOn (Fin T → ℤˣ)) f F
  rw [uniformOn_map_hom f hf] at h2
  simp only [uniformOn_toReal, he, ← Finset.mul_sum] at h2
  have c1 : (Fintype.card (Fin T → ℤˣ) : ℝ) = 2 ^ T := by simp
  have c2 : (Fintype.card (Fin b → ℤˣ) : ℝ) = 2 ^ b := by simp
  rw [c1, c2] at h2
  rw [div_eq_inv_mul, div_eq_inv_mul, ← h2]

section

variable {n b : ℕ} {a : Fin n → ℕ}

/-- The indices of block `j`, computed from the ticks of block `j - 1`. -/
def guess (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2) {T : ℕ} (x : Path n T) (j : ℕ) :
    Idx a :=
  nextIdx M fun i => ((e i).symm (blk (x i) b (j - 1))).2

/-- The trader: in every block `j` with `1 ≤ j < T / b` play the strategy `g i w` in stock `i`,
where `w` is the index of the block. -/
noncomputable def trader (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2)
    (g : ∀ i : Fin n, (Fin (a i) → ZMod 2) → (Fin b → ℤˣ) → Fin b → ℝ) {T : ℕ} (x : Path n T)
    (i : Fin n) (t : Fin T) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (T / b), place T (j * b) (g i (guess e M x j i) (blk (x i) b j)) t

theorem place_ne_zero {T b j : ℕ} (hb : 0 < b) {p : Fin b → ℝ} {t : Fin T}
    (h : place T (j * b) p t ≠ 0) : (t : ℕ) / b = j := by
  unfold place at h
  split_ifs at h with h1
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1.1
    have h2 : r < b := by omega
    rw [hr, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt h2, add_zero]
  · exact absurd rfl h

theorem isTrader_trader (hb : 0 < b) (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2)
    {g : ∀ i : Fin n, (Fin (a i) → ZMod 2) → (Fin b → ℤˣ) → Fin b → ℝ}
    (hg : ∀ i w, IsStrategy (g i w)) (T : ℕ) :
    IsTrader (fun x : Path n T => trader e M g x) := by
  constructor
  · intro x i t
    change |trader e M g x i t| ≤ 1
    unfold trader
    have hz : ∀ j, j ≠ (t : ℕ) / b →
        place T (j * b) (g i (guess e M x j i) (blk (x i) b j)) t = 0 := fun j hj => by
      by_contra h0
      exact hj (place_ne_zero hb h0).symm
    by_cases h : (t : ℕ) / b ∈ Finset.Ico 1 (T / b)
    · rw [Finset.sum_eq_single_of_mem _ h fun j _ hj => hz j hj]
      unfold place
      split_ifs
      · exact (hg i _).1 _ _
      · simp
    · rw [Finset.sum_eq_zero fun j hj => hz j fun h' => h (h' ▸ hj)]
      simp
  · intro t x y hxy i
    unfold trader
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold place
    split_ifs with h
    · have hext : ∀ i' : Fin n, ∀ s < (t : ℕ), extend (x i') s = extend (y i') s :=
        fun i' => extend_congr fun s hs => hxy i' s hs
      have h1 : guess e M x j = guess e M y j := by
        unfold guess
        congr 1
        funext i'
        have : blk (x i') b (j - 1) = blk (y i') b (j - 1) := by
          funext r
          refine hext i' _ ?_
          have hj1 := (Finset.mem_Ico.1 hj).1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
          have h2 := h.1
          have h3 := r.2
          rw [add_mul, one_mul] at h2
          rw [Nat.add_sub_cancel_left]
          omega
        rw [this]
      rw [h1]
      refine (hg i _).2 _ _ _ fun s hs => hext i _ ?_
      have : (s : ℕ) < t - j * b := hs
      omega
    · rfl

/-- The profit of the code in stock `i` on the path `y` of a block. -/
noncomputable def codeProfit (e : Coding b a)
    (g : ∀ i : Fin n, (Fin (a i) → ZMod 2) → (Fin b → ℤˣ) → Fin b → ℝ) (c : Fin n → ℝ) (i : Fin n)
    (y : Fin b → ℤˣ) : ℝ :=
  stockProfit (c i) (g i ((e i).symm y).1 y) y

/-- On the paths of the coded market the trader knows the index of every complete block after the
first. -/
theorem codeProfit_le (hb : 0 < b) (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2)
    (g : ∀ i : Fin n, (Fin (a i) → ZMod 2) → (Fin b → ℤˣ) → Fin b → ℝ) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) {T : ℕ} (w : Seed b a (T / b)) (i : Fin n) :
    ∑ j ∈ Finset.Ico 1 (T / b), codeProfit e g c i (blk (ticks hb e M T w i) b j) ≤
      stockProfit (c i) (trader e M g (ticks hb e M T w) i) (ticks hb e M T w i) := by
  set x := ticks hb e M T w with hx
  have hblk : ∀ j < T / b, ∀ i', blk (x i') b j = e i' (idxAt M w j i', rankAt w j i') :=
    fun j hj i' => idx_rank_eq hb e M w hj i'
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
    (sum_stockProfit_le (hc i) (Finset.Ico 1 (T / b))
      (fun j => place T (j * b) (g i (guess e M x j i) (blk (x i) b j))) (x i))
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
  have h1 : (j + 1) * b ≤ T := (Nat.mul_le_mul_right b hj2).trans (Nat.div_mul_le_self T b)
  rw [stockProfit_place (by rw [add_mul, one_mul] at h1; exact h1)]
  have h2 : guess e M x j i = ((e i).symm (blk (x i) b j)).1 := by
    rw [hblk j hj2, Equiv.symm_apply_apply]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    unfold guess
    simp only [Nat.add_sub_cancel]
    have h3 : (fun i' => ((e i').symm (blk (x i') b m)).2) = rankAt w m := by
      funext i'
      rw [hblk m (by omega), Equiv.symm_apply_apply]
    rw [h3]
    rfl
  rw [codeProfit, ← h2]
  rfl

/-- The expected profit of the trader in the coded market, by the count of complete blocks. -/
theorem expect_trader_ge (hb : 0 < b) (e : Coding b a) (M : RowIdx a → ColIdx b a → ZMod 2)
    (g : ∀ i : Fin n, (Fin (a i) → ZMod 2) → (Fin b → ℤˣ) → Fin b → ℝ) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) {T : ℕ} (hP : RowsUniform (market hb e M T)) :
    ((T / b - 1 : ℕ) : ℝ) * ∑ i, (∑ y, codeProfit e g c i y) / 2 ^ b ≤
      expect (market hb e M T) (fun x => profit c (trader e M g x) x) := by
  have h1 : expect (market hb e M T)
      (fun x => ∑ i, ∑ j ∈ Finset.Ico 1 (T / b), codeProfit e g c i (blk (x i) b j)) ≤
        expect (market hb e M T) (fun x => profit c (trader e M g x) x) := by
    unfold expect market
    rw [sum_map_mul (uniformOn (Seed b a (T / b))) (ticks hb e M T)
        (fun x => ∑ i, ∑ j ∈ Finset.Ico 1 (T / b), codeProfit e g c i (blk (x i) b j)),
      sum_map_mul (uniformOn (Seed b a (T / b))) (ticks hb e M T)
        (fun x => profit c (trader e M g x) x)]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => codeProfit_le hb e M g hc w i) ENNReal.toReal_nonneg
  refine le_trans (le_of_eq ?_) h1
  rw [expect_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expect_sum, ← Nat.card_Ico 1 (T / b), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [expect_row hP i (fun y => codeProfit e g c i (blk y b j)),
    sum_blk (Finset.mem_Ico.1 hj).2]

end

end CausalTradingFairSubmarkets
