/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Gap
public import CausalTradingFairSubmarkets.Samples
public import CausalTradingFairSubmarkets.SmallCurve
public import CausalTradingFairSubmarkets.Breakpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The main theorem for `k`-fair markets

This file specialises the results for general families `K` to the family of all sets of `k` stocks
with one common cost `c ≥ 0`. For `1 ≤ k ≤ n` the optimum `V*` is then `n W_c(1 - k/n)`, by
concavity (`optimum_equal_costs`). This gives
`fair_submarkets_synthesis` and the example with three stocks, `three_stock_example`.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-- `value_limit` and `hindsight_level` apply to the family of all `k`-sets by this fact. -/
theorem cover_allSets {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : IsCover (allSets n k) := by
  refine ⟨fun S hS => ?_, fun i => ?_⟩
  · rw [allSets, Finset.mem_powersetCard] at hS
    exact Finset.card_pos.1 (by omega)
  · obtain ⟨S, hS, -, hc⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ ({i} : Finset (Fin n))) (by simpa using hk) (by simpa using hkn)
    exact ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩, hS (by simp)⟩

theorem maxSize_powersetCard {n k : ℕ} (hkn : k ≤ n) : maxSize (allSets n k) = k := by
  refine le_antisymm (Finset.sup_le fun S hS => (Finset.mem_powersetCard.1 hS).2.le) ?_
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
  exact hS.symm.trans_le (Finset.le_sup (f := Finset.card)
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩))

/-- The equal split is optimal, by concavity: the last remark in Section 6 of the written proof. -/
theorem optimum_equal_costs {n : ℕ} (hn : 1 ≤ n) (K : Finset (Finset (Fin n))) {c : ℝ}
    (hc : 0 ≤ c) :
    optimum (fun _ : Fin n => c) K = n * curve c (1 - (maxSize K : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn' : (maxSize K : ℝ) ≤ n := by exact_mod_cast maxSize_le K
  have hR0 : 0 ≤ 1 - (maxSize K : ℝ) / n := sub_nonneg.2 ((div_le_one hn0).2 hkn')
  rw [optimum]
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 1 - (maxSize K : ℝ) / n, fun _ => ⟨hR0, ?_⟩, ?_, ?_⟩, ?_⟩
  · have : 0 ≤ (maxSize K : ℝ) / n := by positivity
    linarith
  · refine le_of_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp
  · rintro _ ⟨R, hR, hsum, rfl⟩
    have h2 := (curve_concaveOn hc).le_map_sum (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
      (p := R) (fun _ _ => (inv_pos.2 hn0).le) (by simp [hn0.ne']) (fun i _ => (hR i).1)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h2
    have h3 : curve c ((n : ℝ)⁻¹ * ∑ i, R i) ≤ curve c (1 - (maxSize K : ℝ) / n) := by
      refine curve_mono hc (Set.mem_Ici.2 (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => (hR i).1))) (Set.mem_Ici.2 hR0) ?_
      refine (mul_le_mul_of_nonneg_left hsum (inv_pos.2 hn0).le).trans_eq ?_
      field_simp
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hn0.le
    refine le_trans (le_of_eq ?_) h4
    field_simp

/-- The hindsight level in the example with three stocks. -/
theorem three_stock_hindsight (P : ∀ T : ℕ, PMF (Path 3 T))
    (hP : ∀ T, IsFair (allSets 3 2) (P T)) :
    Tendsto (fun T : ℕ => expect (P T) (maxProfit (fun _ : Fin 3 => 3 / 4)) / (3 * (T : ℝ)))
      atTop (𝓝 (5 / 12)) := by
  obtain ⟨-, A, h1, h2⟩ := hindsight_level (fun _ : Fin 3 => 3 / 4) (fun _ => by norm_num)
    (allSets 3 2) (cover_allSets (by norm_num) (by norm_num))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sample_values.2.2.2.2] at h2
  have h3 := h2.div_const 3
  rw [show ((3 : ℕ) : ℝ) * (5 / 12) / 3 = 5 / 12 by norm_num] at h3
  refine h3.congr fun T => ?_
  rw [h1 T (P T) (hP T), div_div, mul_comm (T : ℝ) 3]

/-- **Best causal profit in `k`-fair markets.** Let `1 ≤ k ≤ n` and let every stock have the same
cost `c ≥ 0`. The value over all `k`-fair laws and all traders is at most `n T W_c(1 - k/n)` at
every horizon `T ≥ 1`, and the value per stock and tick tends to `W_c(1 - k/n)`. The curve `W_c` is
concave on `[0, 1]`, vanishes at `0`, and equals the hindsight level `w_c` from the threshold `r_c`
on. For `3` stocks with every pair fair and cost `3/4` the limit `W_{3/4}(1/3)` is `0.39316` up to
an error below `10⁻⁵`, while under every sequence of such laws the expected hindsight profit per
stock and tick tends to `5/12 = 0.41666…`. -/
theorem fair_submarkets_synthesis (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (c : ℝ) (hc : 0 ≤ c) :
    (∀ T : ℕ, 1 ≤ T →
        value (fun _ : Fin n => c) (allSets n k) T ≤ (n : ℝ) * T * curve c (1 - (k : ℝ) / n)) ∧
      Tendsto (fun T : ℕ => value (fun _ : Fin n => c) (allSets n k) T / ((n : ℝ) * T)) atTop
        (𝓝 (curve c (1 - (k : ℝ) / n))) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (curve c) ∧
      curve c 0 = 0 ∧
      (∀ R ∈ Set.Icc (threshold c) 1, curve c R = hindsightLevel c) ∧
      |curve (3 / 4) (1 / 3) - 0.39316| < 1e-5 ∧
      ∀ P : ∀ T : ℕ, PMF (Path 3 T), (∀ T, IsFair (allSets 3 2) (P T)) →
        Tendsto (fun T : ℕ => expect (P T) (maxProfit (fun _ : Fin 3 => 3 / 4)) / (3 * (T : ℝ)))
          atTop (𝓝 (5 / 12)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  obtain ⟨-, h2, h3⟩ := value_limit (fun _ : Fin n => c) (fun _ => hc) (allSets n k)
    (cover_allSets hk hkn)
  rw [optimum_equal_costs (hk.trans hkn) _ hc, maxSize_powersetCard hkn] at h2 h3
  refine ⟨fun T hT => (h2 T hT).trans_eq (by ring), ?_,
    (curve_concaveOn hc).subset (fun x hx => hx.1) (convex_Icc 0 1), curve_zero hc,
    fun R hR => curve_eq_level hc hR.1, ?_, three_stock_hindsight⟩
  · have h4 := h3.div_const (n : ℝ)
    rw [mul_div_cancel_left₀ _ hn0] at h4
    refine h4.congr fun T => ?_
    rw [div_div, mul_comm (T : ℝ)]
  · obtain ⟨h5, h6⟩ := sample_values.2.2.2.1
    rw [abs_lt]
    constructor <;> norm_num at h5 h6 ⊢ <;> linarith

/-- Three stocks, every pair fair, cost `3/4`. At every horizon `T ≥ 1` no trader averages more than
`0.39317` per stock and tick under any such law. At all large horizons some such law and some trader
average more than `0.39316`. The expected hindsight profit per stock and tick tends to `5/12` under
every sequence of such laws. -/
theorem three_stock_example :
    (∀ T : ℕ, 1 ≤ T → ∀ (P : PMF (Path 3 T)) (h : Path 3 T → Fin 3 → Fin T → ℝ),
        IsFair (allSets 3 2) P → IsTrader h →
        expect P (fun x => profit (fun _ => 3 / 4) (h x) x) / (3 * (T : ℝ)) ≤ 0.39317) ∧
      (∀ᶠ T : ℕ in atTop, ∃ (P : PMF (Path 3 T)) (h : Path 3 T → Fin 3 → Fin T → ℝ),
        IsFair (allSets 3 2) P ∧ IsTrader h ∧
        0.39316 < expect P (fun x => profit (fun _ => 3 / 4) (h x) x) / (3 * (T : ℝ))) ∧
      ∀ P : ∀ T : ℕ, PMF (Path 3 T), (∀ T, IsFair (allSets 3 2) (P T)) →
        Tendsto (fun T : ℕ => expect (P T) (maxProfit (fun _ : Fin 3 => 3 / 4)) / (3 * (T : ℝ)))
          atTop (𝓝 (5 / 12)) := by
  have hc : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have hcov : IsCover (allSets 3 2) := cover_allSets (by norm_num) (by norm_num)
  have hopt : optimum (fun _ : Fin 3 => (3 / 4 : ℝ)) (allSets 3 2) = 3 * curve (3 / 4) (1 / 3) := by
    rw [optimum_equal_costs (by norm_num) _ hc, maxSize_powersetCard (by norm_num)]
    norm_num
  obtain ⟨h5, h6⟩ := sample_values.2.2.2.1
  refine ⟨fun T hT P h hP hh => ?_, ?_, three_stock_hindsight⟩
  · have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have h1 := expect_profit_le hT (fun _ => hc) hcov hP hh
    rw [hopt] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hlow : (0.39316 : ℝ) < curve (3 / 4) (1 / 3) :=
      lt_of_lt_of_le (by norm_num) curve_three_quarters.1
    have h2 := (value_limit (fun _ : Fin 3 => (3 / 4 : ℝ)) (fun _ => hc) _ hcov).2.2
    rw [hopt] at h2
    filter_upwards [h2.eventually (lt_mem_nhds (show (3 : ℝ) * 0.39316 < 3 * curve (3 / 4) (1 / 3) by
      linarith)), eventually_ge_atTop 1] with T h3 hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [lt_div_iff₀ hT0] at h3
    obtain ⟨_, ⟨P, h, hP, hh, rfl⟩, h4⟩ :=
      exists_lt_of_lt_csSup ⟨0, valueSet_nonempty (fun _ : Fin 3 => (3 / 4 : ℝ)) (allSets 3 2) T⟩ h3
    refine ⟨P, h, hP, hh, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    linarith

end CausalTradingFairSubmarkets
