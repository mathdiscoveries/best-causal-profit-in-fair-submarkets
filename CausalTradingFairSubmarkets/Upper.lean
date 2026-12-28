/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Average
public import CausalTradingFairSubmarkets.Cycles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The profit bound at every horizon

This file proves Part A: `profit_bound` for each stock and `profit_bound_equal_costs` for equal
costs. The bound for one stock (Lemma 4 of the written proof) holds here without an error term,
because the first cycle starts at the depth that minimises the difference of the two potentials. The
information about one stock is defined as the supremum of the expected sums of admissible scores,
which need not be attained. Gibbs' inequality bounds the sum of these numbers over the stocks by the
entropy deficit in nats.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- The tick sequence `x`, extended by `1` after the horizon. -/
def extend {T : ℕ} (x : Fin T → ℤˣ) (t : ℕ) : ℤˣ := if h : t < T then x ⟨t, h⟩ else 1

theorem extend_coe {T : ℕ} (x : Fin T → ℤˣ) (t : Fin T) : extend x t = x t := by
  simp [extend]

theorem held_succ {T : ℕ} (g : Fin T → ℝ) (t : Fin T) : held g (t + 1) = g t := by
  simp [held]

theorem abs_held_le {T : ℕ} {g : Fin T → ℝ} (hg : ∀ t, |g t| ≤ 1) (t : ℕ) : |held g t| ≤ 1 := by
  unfold held
  split_ifs
  · exact hg _
  · simp

/-- The profit as a sum over natural numbers. -/
theorem stockProfit_eq {T : ℕ} (c : ℝ) (g : Fin T → ℝ) (x : Fin T → ℤˣ) :
    stockProfit c g x = ∑ t ∈ Finset.range T, held g (t + 1) * ((extend x t : ℤ) : ℝ) -
      c * ∑ t ∈ Finset.range (T + 1), |held g (t + 1) - held g t| := by
  rw [stockProfit, Finset.sum_range (fun t => held g (t + 1) * ((extend x t : ℤ) : ℝ))]
  simp only [held_succ, extend_coe]

/-- The total of the constants along a path. -/
noncomputable def gainSum (c β : ℝ) (M : ℕ) (d₀ : ℤ) (x : ℕ → ℤˣ) (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, gain c β M (stateAt M d₀ x t) (x t)

/-- The expectation of the constants under fair ticks. -/
theorem sum_gainSum {c β : ℝ} {M : ℕ} (hc : 0 ≤ c) (hβ : 0 < β) (hMd : M = maxDepth c β)
    (d₀ : ℤ) {T m : ℕ} (hm : m ≤ T) :
    ∑ x : Fin T → ℤˣ, (∏ _s : Fin T, (1 / 2 : ℝ)) *
        (gainSum c β M d₀ (extend x) m + potV c β M (stateAt M d₀ (extend x) m).2) =
      potV c β M d₀ - m * psi c β := by
  have hw : ∑ _a : ℤˣ, (1 / 2 : ℝ) = 1 := by simp
  induction m with
  | zero =>
    simp only [gainSum, stateAt, Finset.range_zero, Finset.sum_empty, zero_add, ← Finset.sum_mul]
    rw [sum_prod_weights (J := Fin T) (fun _ : ℤˣ => (1 / 2 : ℝ)) hw]
    simp
  | succ m ih =>
    have hmT : m < T := hm
    have hcong : ∀ (x : Fin T → ℤˣ) (b : ℤˣ), ∀ s < m,
        extend (Function.update x ⟨m, hmT⟩ b) s = extend x s := fun x b s hs => by
      have hsT : s < T := hs.trans hmT
      simp only [extend, hsT, dite_true]
      exact Function.update_of_ne (fun h => hs.ne (Fin.mk.inj h)) _ _
    have h1 := sum_update_avg (J := Fin T) (fun _ : ℤˣ => (1 / 2 : ℝ)) hw ⟨m, hmT⟩
      (fun x u => gain c β M (stateAt M d₀ (extend x) m) u +
        potV c β M (step M (stateAt M d₀ (extend x) m) u).2) (fun x a b => by
          rw [stateAt_congr M d₀ (hcong x b)])
    have h2 : ∀ x : Fin T → ℤˣ, gainSum c β M d₀ (extend x) (m + 1) +
        potV c β M (stateAt M d₀ (extend x) (m + 1)).2 =
        gainSum c β M d₀ (extend x) m + (gain c β M (stateAt M d₀ (extend x) m) (x ⟨m, hmT⟩) +
          potV c β M (step M (stateAt M d₀ (extend x) m) (x ⟨m, hmT⟩)).2) := fun x => by
      have : extend x m = x ⟨m, hmT⟩ := by simp [extend, hmT]
      rw [gainSum, Finset.sum_range_succ, stateAt, this, gainSum, add_assoc]
    simp only [h2, mul_add, Finset.sum_add_distrib] at h1 ih ⊢
    rw [h1]
    have h3 : ∀ x : Fin T → ℤˣ, ∑ a : ℤˣ, 1 / 2 * gain c β M (stateAt M d₀ (extend x) m) a +
        ∑ a : ℤˣ, 1 / 2 * potV c β M (step M (stateAt M d₀ (extend x) m) a).2 =
          potV c β M (stateAt M d₀ (extend x) m).2 - psi c β := fun x => by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib,
        gain_potV_sum hc hβ hMd]
      ring
    have h4 : ∑ x : Fin T → ℤˣ, (∏ _s : Fin T, (1 / 2 : ℝ)) * psi c β = psi c β := by
      rw [← Finset.sum_mul, sum_prod_weights (J := Fin T) (fun _ : ℤˣ => (1 / 2 : ℝ)) hw, one_mul]
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, h3, mul_sub, Finset.sum_sub_distrib, h4]
    push_cast
    linarith [ih hmT.le]

/-- The bound of Lemma 4 of the written proof along one path. -/
theorem stockProfit_le_score {c β : ℝ} {M : ℕ} (hc : 0 ≤ c) (hβ : 0 < β) (hM : 2 * c < M)
    (hM0 : 0 < M) (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β) {d₀ : ℤ}
    (h0 : 0 ≤ d₀) (h1 : d₀ + 1 ≤ M) {T : ℕ} (g : Fin T → ℝ) (x : Fin T → ℤˣ) :
    β * stockProfit c g x ≤
      ∑ t : Fin T, score c β M (stateAt M d₀ (extend x) t) (g t) (x t) -
        gainSum c β M d₀ (extend x) T - potL c β M 0 (stateAt M d₀ (extend x) T).2 +
          potL c β M 0 d₀ := by
  have h2 := score_sum_ge hc hβ hM hM0 hf h0 h1 (extend x) (held g) (by simp [held]) T
  obtain ⟨g0, g1⟩ := stateAt_mem hM0 h0 h1 (extend x) T
  have hz0 : (0 : ℝ) ≤ (stateAt M d₀ (extend x) T).2 := by exact_mod_cast g0
  have hz1 : ((stateAt M d₀ (extend x) T).2 : ℝ) + 1 ≤ M := by exact_mod_cast g1
  have h3 := potL_sub_le hc hβ hM hM0 hf 0
    ((((stateAt M d₀ (extend x) T).1 : ℤ) : ℝ) * held g T) hz0 hz1
  have h4 : |0 - (((stateAt M d₀ (extend x) T).1 : ℤ) : ℝ) * held g T| =
      |held g (T + 1) - held g T| := by
    have : held g (T + 1) = 0 := by simp [held]
    rw [this, zero_sub, zero_sub, abs_neg, abs_neg, abs_mul, abs_tick, one_mul]
  rw [h4] at h3
  rw [stockProfit_eq, Finset.sum_range_succ (fun t => |held g (t + 1) - held g t|)]
  have h5 : ∑ t ∈ Finset.range T, score c β M (stateAt M d₀ (extend x) t) (held g (t + 1))
      (extend x t) = ∑ t : Fin T, score c β M (stateAt M d₀ (extend x) t) (g t) (x t) := by
    rw [Finset.sum_range]
    simp only [held_succ, extend_coe]
  rw [h5] at h2
  unfold gainSum
  linarith

/-- Lemma 4 of the written proof without the constant: the expected profit in terms of the expected
scores. The positions `G x` may use the whole path `x`. -/
theorem expect_stockProfit_le {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) :
    ∃ d₀ : ℤ, 0 ≤ d₀ ∧ d₀ + 1 ≤ maxDepth c β ∧
      ∀ {n T : ℕ} (P : PMF (Path n T)), RowsUniform P → ∀ (i : Fin n)
        (G : Path n T → Fin T → ℝ),
        β * expect P (fun x => stockProfit c (G x) (x i)) ≤
          expect P (fun x => ∑ t : Fin T, score c β (maxDepth c β)
            (stateAt (maxDepth c β) d₀ (extend (x i)) t) (G x t) (x i t)) + T * psi c β := by
  obtain ⟨hg, hle, -, -⟩ := maxDepth_spec c β hc hβ
  have hf : Real.sinh (β * ((maxDepth c β : ℝ) - 2 * c)) ≤ maxDepth c β * Real.sinh β := hg.1
  obtain ⟨hM, hM0⟩ := base_facts hle
  obtain ⟨M, hMd⟩ : ∃ M, M = maxDepth c β := ⟨_, rfl⟩
  rw [← hMd] at hM hM0 hf ⊢
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image (Finset.range M)
    (fun d => potL c β M 0 (d : ℝ) - potV c β M (d : ℝ)) ⟨0, Finset.mem_range.2 hM0⟩
  have hdM : d < M := Finset.mem_range.1 hd
  refine ⟨d, by positivity, by exact_mod_cast hdM, ?_⟩
  intro n T P hP i G
  have h0 : (0 : ℤ) ≤ (d : ℤ) := by positivity
  have h1 : (d : ℤ) + 1 ≤ M := by exact_mod_cast hdM
  have hpath : ∀ x : Path n T, β * stockProfit c (G x) (x i) ≤
      (∑ t : Fin T, score c β M (stateAt M d (extend (x i)) t) (G x t) (x i t)) -
        ((gainSum c β M d (extend (x i)) T +
          potV c β M (stateAt M d (extend (x i)) T).2) - potV c β M d) := by
    intro x
    have h2 := stockProfit_le_score hc hβ hM hM0 hf h0 h1 (G x) (x i)
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 h0 h1 (extend (x i)) T
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le g0
    have h3 := hmin e (Finset.mem_range.2 (by rw [he] at g1; exact_mod_cast g1))
    rw [he]
    rw [he] at h2
    push_cast at h2 ⊢
    linarith
  have h2 := expect_mono P hpath
  rw [expect_sub, expect_sub, expect_const,
    expect_row hP i (fun y => gainSum c β M d (extend y) T +
      potV c β M (stateAt M d (extend y) T).2)] at h2
  have h3 := sum_gainSum hc hβ hMd (d : ℤ) (le_refl T)
  have h4 : β * expect P (fun x => stockProfit c (G x) (x i)) =
      expect P (fun x => β * stockProfit c (G x) (x i)) := by
    simp only [expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : (∑ y : Fin T → ℤˣ, (gainSum c β M d (extend y) T +
      potV c β M (stateAt M d (extend y) T).2)) / 2 ^ T = potV c β M (d : ℤ) - T * psi c β := by
    rw [← h3, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
    ring
  rw [h5, Int.cast_natCast] at h2
  rw [h4]
  linarith

/-! ### Information about one stock -/

/-- The expected sums of admissible scores for stock `i`. A score `ℓ t x u` of the tick `u` at time
`t` may use the ticks of all stocks before `t`, and the average of `exp (ℓ t x u)` over the two
ticks `u` is at most `1`. -/
def scoreSet {n T : ℕ} (P : PMF (Path n T)) (i : Fin n) : Set ℝ :=
  {v : ℝ | ∃ l : Fin T → Path n T → ℤˣ → ℝ, (∀ t x, ∑ u : ℤˣ, Real.exp (l t x u) ≤ 2) ∧
    (∀ t x y, (∀ j, ∀ s < t, x j s = y j s) → l t x = l t y) ∧
      v = expect P (fun x => ∑ t, l t x (x i t))}

/-- The information, in nats, that the past carries about stock `i`: the supremum of the expected
sums of admissible scores. It replaces the sum of conditional entropy deficits in Lemma 4 of the
written proof. -/
noncomputable def info {n T : ℕ} (P : PMF (Path n T)) (i : Fin n) : ℝ := sSup (scoreSet P i)

theorem le_log_two_of_sum_exp {l : ℤˣ → ℝ} (h : ∑ u : ℤˣ, Real.exp (l u) ≤ 2) (u : ℤˣ) :
    l u ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le two_pos]
  exact (Finset.single_le_sum (fun v _ => (Real.exp_pos (l v)).le) (Finset.mem_univ u)).trans h

theorem scoreSet_le {n T : ℕ} (P : PMF (Path n T)) (i : Fin n) {v : ℝ} (hv : v ∈ scoreSet P i) :
    v ≤ T * Real.log 2 := by
  obtain ⟨l, h1, -, rfl⟩ := hv
  refine (expect_mono P (g := fun _ => T * Real.log 2) fun x => ?_).trans_eq (expect_const _ _)
  refine (Finset.sum_le_sum fun t _ => le_log_two_of_sum_exp (h1 t x) (x i t)).trans_eq ?_
  simp

theorem zero_mem_scoreSet {n T : ℕ} (P : PMF (Path n T)) (i : Fin n) : 0 ∈ scoreSet P i :=
  ⟨fun _ _ _ => 0, fun _ _ => by simp, fun _ _ _ _ => rfl, by simp [expect]⟩

theorem info_mem {n T : ℕ} (P : PMF (Path n T)) (i : Fin n) :
    0 ≤ info P i ∧ info P i ≤ T * Real.log 2 :=
  ⟨le_csSup ⟨_, fun _ hv => scoreSet_le P i hv⟩ (zero_mem_scoreSet P i),
    csSup_le ⟨0, zero_mem_scoreSet P i⟩ fun _ hv => scoreSet_le P i hv⟩

/-- The deficit in nats. -/
theorem deficit_mul_log {n T : ℕ} (P : PMF (Path n T)) :
    deficit P * Real.log 2 =
      ∑ x, (P x).toReal * Real.log (P x).toReal + n * T * Real.log 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [deficit, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  field_simp
  ring

/-- The sum over the stocks of the expected totals of admissible scores, one family for every stock,
is bounded by the deficit in nats. This replaces the chain rule and subadditivity in Section 6 of the written proof. -/
theorem sum_score_le {n T : ℕ} (P : PMF (Path n T)) (v : Fin n → ℝ)
    (hv : ∀ i, v i ∈ scoreSet P i) : ∑ i, v i ≤ deficit P * Real.log 2 := by
  choose l h1 h2 h3 using hv
  let w : (Fin n → ℤˣ) → ℝ := fun _ => (1 / 2) ^ n
  have hw : ∑ a, w a = 1 := by simp [w]
  let sw : (Fin T → Fin n → ℤˣ) ≃ Path n T := Equiv.piComm _
  have hZ := prod_predictable_le w (fun _ => by positivity) hw
    (fun t y a => ∏ i, Real.exp (l i t (sw y) (a i)))
    (fun t y a => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    (fun t y => by
      have e : ∑ a : Fin n → ℤˣ, ∏ i, Real.exp (l i t (sw y) (a i)) =
          ∏ i, ∑ u : ℤˣ, Real.exp (l i t (sw y) u) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      simp only [w]
      rw [← Finset.mul_sum, e]
      have h4 : ∏ i, ∑ u : ℤˣ, Real.exp (l i t (sw y) u) ≤ ∏ _i : Fin n, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun u _ => (Real.exp_pos _).le)
          fun i _ => h1 i t (sw y)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
      calc _ ≤ (1 / 2 : ℝ) ^ n * 2 ^ n := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun t x y hxy => by
      funext a
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [h2 i t (sw x) (sw y) fun j s hs => congrFun (hxy s hs) j])
  let Z : Path n T → ℝ := fun x => ∏ t, ∏ i, Real.exp (l i t x (x i t))
  have hZ' : ((1 / 2 : ℝ) ^ n) ^ T * ∑ x, Z x ≤ 1 := by
    refine le_trans (le_of_eq ?_) hZ
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv sw _ _ fun y => ?_).symm
    simp only [w, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Z]
    rfl
  have h5 := sum_mul_log_le (fun x => (P x).toReal) Z (fun x => ENNReal.toReal_nonneg)
    (sum_toReal P) (fun x => Finset.prod_pos fun t _ => Finset.prod_pos fun i _ => Real.exp_pos _)
    (by positivity) hZ'
  have h6 : ∀ x, Real.log (Z x) = ∑ i, ∑ t, l i t x (x i t) := by
    intro x
    simp only [Z]
    simp only [← Real.exp_sum]
    rw [Real.log_exp, Finset.sum_comm]
  have h7 : ∑ i, v i = ∑ x, (P x).toReal * Real.log (Z x) := by
    simp only [h6, h3]
    exact (expect_sum Finset.univ P fun i x => ∑ t, l i t x (x i t)).symm
  rw [h7, deficit_mul_log]
  refine h5.trans_eq ?_
  rw [← pow_mul, Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem sum_info_le {n T : ℕ} (P : PMF (Path n T)) :
    ∑ i, info P i ≤ deficit P * Real.log 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∀ i, ∃ v ∈ scoreSet P i, info P i - ε / ((n : ℝ) + 1) < v := fun i =>
    exists_lt_of_lt_csSup ⟨0, zero_mem_scoreSet P i⟩ (sub_lt_self _ (by positivity))
  choose v hv hlt using h1
  have h2 := sum_score_le P v hv
  have h3 : ∑ i, info P i ≤ ∑ i, (v i + ε / ((n : ℝ) + 1)) :=
    Finset.sum_le_sum fun i _ => by linarith [hlt i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h3
  have h4 : (n : ℝ) * (ε / ((n : ℝ) + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hn]
    nlinarith
  linarith

/-- This takes the place of equation (3.1) of the written proof, with `info P i` instead of the
conditional-entropy number `J`. -/
theorem expect_trader_le {n T : ℕ} (hT : 1 ≤ T) {c : ℝ} (hc : 0 ≤ c) (P : PMF (Path n T))
    (hP : RowsUniform P) (i : Fin n) (G : Path n T → Fin T → ℝ) (hG : ∀ x t, |G x t| ≤ 1)
    (hcausal : ∀ (t : Fin T) (x y : Path n T), (∀ j, ∀ s < t, x j s = y j s) → G x t = G y t) :
    expect P (fun x => stockProfit c (G x) (x i)) ≤
      T * curve c (info P i / (T * Real.log 2)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← div_le_iff₀' hT0]
  refine le_curve fun β hβ => ?_
  obtain ⟨d, h0, h1, h⟩ := expect_stockProfit_le hc hβ
  obtain ⟨-, hle, -, -⟩ := maxDepth_spec c β hc hβ
  obtain ⟨hM, hM0⟩ := base_facts hle
  have h2 := h P hP i G
  have h3 : expect P (fun x => ∑ t : Fin T, score c β (maxDepth c β)
      (stateAt (maxDepth c β) d (extend (x i)) t) (G x t) (x i t)) ≤ info P i := by
    refine le_csSup ⟨_, fun _ hv => scoreSet_le P i hv⟩
      ⟨fun t x u => score c β (maxDepth c β)
        (stateAt (maxDepth c β) d (extend (x i)) t) (G x t) u, fun t x => ?_, fun t x y hxy => ?_,
        rfl⟩
    · obtain ⟨g0, g1⟩ := stateAt_mem hM0 h0 h1 (extend (x i)) t
      exact exp_score_sum_le hβ hM hM0 g0 g1 (hG x t)
    · funext u
      simp only
      rw [hcausal t x y hxy, stateAt_congr (y := extend (y i))]
      intro s hs
      have hsT : s < T := hs.trans t.2
      simp only [extend, hsT, dite_true]
      exact hxy i ⟨s, hsT⟩ hs
  have e : info P i / (T * Real.log 2) * Real.log 2 = info P i / T := by field_simp
  rw [e, div_le_div_iff₀ hT0 hβ]
  have e2 : (info P i / T + psi c β) * T = info P i + T * psi c β := by field_simp
  rw [e2]
  linarith

/-- **Part A.** Let `T ≥ 1`, let the costs be nonnegative, and let every row of the law `P` be
uniform. For every trader there are numbers `R i` in `[0, 1]` with sum at most `D / T`, where `D` is
the entropy deficit of `P`, such that the expected profit in each stock `i` is at most
`T W_{c i}(R i)`. -/
theorem profit_bound {n T : ℕ} (hT : 1 ≤ T) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (P : PMF (Path n T)) (hP : RowsUniform P)
    (h : Path n T → Fin n → Fin T → ℝ) (hh : IsTrader h) :
    ∃ R : Fin n → ℝ, (∀ i, R i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, R i ≤ deficit P / T ∧
      ∀ i, expect P (fun x => stockProfit (c i) (h x i) (x i)) ≤ T * curve (c i) (R i) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun i => info P i / (T * Real.log 2), fun i => ⟨?_, ?_⟩, ?_, fun i => ?_⟩
  · exact div_nonneg (info_mem P i).1 (by positivity)
  · rw [div_le_one (by positivity)]
    exact (info_mem P i).2
  · rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hT0]
    have := mul_le_mul_of_nonneg_right (sum_info_le P) hT0.le
    linarith
  · exact expect_trader_le hT (hc i) P hP i (fun x => h x i) (fun x t => hh.1 x i t)
      fun t x y hxy => hh.2 t x y hxy i

/-- **Part A for equal costs.** If every row of the law `P` is uniform and all `n ≥ 1` stocks have
the same cost `c ≥ 0`, then at every horizon `T ≥ 1` the expected total profit of every trader is at
most `n T W_c(D / (n T))`, where `D` is the entropy deficit of `P`. -/
theorem profit_bound_equal_costs {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) (c : ℝ) (hc : 0 ≤ c)
    (P : PMF (Path n T)) (hP : RowsUniform P)
    (h : Path n T → Fin n → Fin T → ℝ) (hh : IsTrader h) :
    expect P (fun x => profit (fun _ => c) (h x) x) ≤
      (n : ℝ) * T * curve c (deficit P / ((n : ℝ) * T)) := by
  obtain ⟨R, hR, hsum, hprof⟩ := profit_bound hT (fun _ => c) (fun _ => hc) P hP h hh
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : expect P (fun x => profit (fun _ => c) (h x) x) ≤ ∑ i, T * curve c (R i) := by
    unfold profit
    rw [expect_sum]
    exact Finset.sum_le_sum fun i _ => hprof i
  refine h1.trans ?_
  have h2 := (curve_concaveOn hc).le_map_sum (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
    (p := R) (fun _ _ => (inv_pos.2 hn0).le) (by simp [hn0.ne']) (fun i _ => (hR i).1)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h2
  have h3 : curve c ((n : ℝ)⁻¹ * ∑ i, R i) ≤ curve c (deficit P / ((n : ℝ) * T)) := by
    refine curve_mono hc (Set.mem_Ici.2 (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => (hR i).1))) (Set.mem_Ici.2 (div_nonneg (deficit_nonneg P)
        (by positivity))) ?_
    have := mul_le_mul_of_nonneg_left hsum (inv_pos.2 hn0).le
    refine this.trans_eq ?_
    field_simp
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (show 0 ≤ (n : ℝ) * T by positivity)
  rw [← Finset.mul_sum]
  refine le_trans (le_of_eq ?_) h4
  field_simp

end CausalTradingFairSubmarkets
