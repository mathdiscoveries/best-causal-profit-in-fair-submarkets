/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Trader
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair markets with nearly optimal profit

`exists_good_market` takes the place of the lower bound (7.1) and the entropy count (7.3) of the
written proof. Let the costs be nonnegative and let `K` be a family of nonempty sets that covers
all stocks. For information rates `R i` strictly between `0` and `r_{c i}` with total below `n - κ`, some
`K`-fair market and trader earn nearly `∑ i, W_{c i}(R i)` per tick at all large horizons, and the
entropy deficit per tick is at most about `∑ i, R i`.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

theorem exists_good_market {n : ℕ} {K : Finset (Finset (Fin n))} (hK : IsCover K)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {R : Fin n → ℝ}
    (hR : ∀ i, R i ∈ Set.Ioo 0 (threshold (c i))) (hsum : ∑ i, R i < (n : ℝ) - maxSize K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧
        T * (∑ i, curve (c i) (R i) - ε) ≤ expect P (fun x => profit c (h x) x) ∧
          deficit P ≤ T * (∑ i, R i + ε) := by
  set γ : ℝ := (n : ℝ) - maxSize K - ∑ i, R i with hγ
  have hγ0 : 0 < γ := sub_pos.2 hsum
  set ε₁ : ℝ := min (ε / 2) (γ / 2) / (n + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁m : ε₁ * (n + 1) = min (ε / 2) (γ / 2) := by rw [hε₁]; field_simp
  have hnε : n * ε₁ ≤ ε / 2 := by nlinarith [min_le_left (ε / 2) (γ / 2)]
  have hnγ : n * ε₁ ≤ γ / 2 := by nlinarith [min_le_right (ε / 2) (γ / 2)]
  have hcode := eventually_all.2 fun i : Fin n => exists_code (hc i) (hR i) hε₁0
  have hγt : Tendsto (fun b : ℕ => (b : ℝ) * (γ / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  obtain ⟨b, hb1, hb2, hb0⟩ := (hcode.and ((hγt.eventually_ge_atTop ((n : ℝ) + 1)).and
    (eventually_gt_atTop 0))).exists
  choose a ha haR e g hg hprof using hb1
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hRs : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => (hR i).1.le
  have hasum : ∑ i, (a i : ℝ) ≤ b * (∑ i, R i + n * ε₁) := by
    refine (Finset.sum_le_sum fun i _ => haR i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  have hmat : ∀ S ∈ K, ∑ i, a i + n + 1 + S.card * b ≤ n * b := by
    intro S hS
    have h1 : (S.card : ℝ) ≤ maxSize K := by
      exact_mod_cast Finset.le_sup (f := Finset.card) hS
    have h2 := mul_le_mul_of_nonneg_left h1 hbr.le
    have h3 := mul_le_mul_of_nonneg_left hnγ hbr.le
    have h4 : ((∑ i, a i + n + 1 + S.card * b : ℕ) : ℝ) ≤ ((n * b : ℕ) : ℝ) := by
      push_cast
      have h5 : (b : ℝ) * γ = b * n - b * maxSize K - b * ∑ i, R i := by rw [hγ]; ring
      linarith
    exact_mod_cast h4
  obtain ⟨M, hM⟩ := exists_matrix a ha K hmat
  set A : ℝ := ∑ i, (curve (c i) (R i) - ε₁) with hA
  have hAe : A = ∑ i, curve (c i) (R i) - n * ε₁ := by
    rw [hA, Finset.sum_sub_distrib]; simp
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop ⌈4 * b * |A| / ε⌉₊,
    eventually_ge_atTop ⌈2 * n * b / ε⌉₊] with T hT1 hT2 hT3
  have hfair := isFair_market hb0 e hM T
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have t2 : 2 * b * |A| ≤ T * (ε / 2) := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hT2)
    rw [div_le_iff₀ hε] at this
    linarith
  have t3 : (n : ℝ) * b ≤ T * (ε / 2) := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hT3)
    rw [div_le_iff₀ hε] at this
    linarith
  have hN : 1 ≤ T / b := Nat.div_pos hT1 hb0
  have hNb : ((T / b : ℕ) : ℝ) * b ≤ T := by exact_mod_cast Nat.div_mul_le_self T b
  have hNb' : (T : ℝ) ≤ (T / b : ℕ) * b + b := by
    exact_mod_cast (Nat.lt_div_mul_add hb0 (a := T)).le
  refine ⟨market hb0 e M T, trader e M g, hfair, isTrader_trader hb0 e M hg T, ?_, ?_⟩
  · refine le_trans ?_ (expect_trader_ge hb0 e M g hc (rowsUniform_of_isFair hK hfair))
    have h1 : ∑ i, (b : ℝ) * (curve (c i) (R i) - ε₁) ≤
        ∑ i, (∑ y, codeProfit e g c i y) / 2 ^ b := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [le_div_iff₀ (by positivity)]
      exact hprof i
    rw [← Finset.mul_sum, ← hA] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    rw [Nat.cast_sub hN, Nat.cast_one]
    have h2 : (T - ((T / b : ℕ) - 1) * b) * A ≤ 2 * b * |A| := by
      have h3 : 0 ≤ (T : ℝ) - ((T / b : ℕ) - 1) * b := by linarith
      calc _ ≤ (T - ((T / b : ℕ) - 1) * b) * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg A)
    have h4 := mul_le_mul_of_nonneg_left hnε hT0
    have h5 : (T : ℝ) * A = T * ∑ i, curve (c i) (R i) - T * (n * ε₁) := by rw [hAe]; ring
    linarith
  · refine (deficit_market_le hb0 ha e M hT1).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hasum (Nat.cast_nonneg (α := ℝ) (T / b))
    have h2 := mul_le_mul_of_nonneg_right hNb (show 0 ≤ ∑ i, R i + n * ε₁ by positivity)
    have h3 := mul_le_mul_of_nonneg_left hnε hT0
    linarith

end CausalTradingFairSubmarkets
