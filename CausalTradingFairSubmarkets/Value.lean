/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Achieve
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact value

This file proves Part B (`value_limit`). The upper bound at every horizon is Part A together with
the bound of the entropy deficit of a fair law. If `κ < n`, the lower bound moves an optimal
vector of information rates into the open region of `exists_good_market`. If `κ = n`, the optimum is
`0` and the flat trader is enough.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

theorem maxSize_le {n : ℕ} (K : Finset (Finset (Fin n))) : maxSize K ≤ n :=
  Finset.sup_le fun S _ => by simpa using Finset.card_le_univ S

/-- The deficit bound in Section 6 of the written proof. -/
theorem deficit_le_maxSize {n T : ℕ} {K : Finset (Finset (Fin n))} {P : PMF (Path n T)}
    (hP : IsFair K P) : deficit P ≤ ((n : ℝ) - maxSize K) * T := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simpa [maxSize] using deficit_le P
  · obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup K hK Finset.card
    have := deficit_le_of_isFair hP hS
    rwa [maxSize, h]

/-- The maximum that defines `V*` is attained. -/
theorem optimum_isGreatest {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) :
    IsGreatest (budgetTotals c ((n : ℝ) - maxSize K)) (optimum c K) := by
  set B : ℝ := (n : ℝ) - maxSize K with hB
  have hB0 : 0 ≤ B := sub_nonneg.2 (by exact_mod_cast maxSize_le K)
  let D : Set (Fin n → ℝ) := (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩ {R | ∑ i, R i ≤ B}
  have hD : IsCompact D := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hne : D.Nonempty := ⟨0, fun _ _ => by simp, by simpa using hB0⟩
  have hcont : ContinuousOn (fun R : Fin n → ℝ => ∑ i, curve (c i) (R i)) D := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ((curve_continuousOn (hc i)).mono Set.Icc_subset_Ici_self).comp
      (continuous_apply i).continuousOn fun R hR => hR.1 i (Set.mem_univ i)
  obtain ⟨R, hR, hmax⟩ := hD.exists_isMaxOn hne hcont
  have hg : IsGreatest (budgetTotals c B) (∑ i, curve (c i) (R i)) := by
    refine ⟨⟨R, fun i => hR.1 i (Set.mem_univ i), hR.2, rfl⟩, ?_⟩
    rintro _ ⟨R', h1, h2, rfl⟩
    exact hmax (show R' ∈ D from ⟨fun i _ => h1 i, h2⟩)
  have : optimum c K = ∑ i, curve (c i) (R i) := hg.csSup_eq
  rwa [this]

theorem optimum_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) : 0 ≤ optimum c K := by
  obtain ⟨R, h1, -, h⟩ := (optimum_isGreatest hc K).1
  rw [h]
  exact Finset.sum_nonneg fun i _ => curve_nonneg _ _ (hc i) (h1 i).1

/-- The upper bound of Part B for one law and one trader. -/
theorem expect_profit_le {n T : ℕ} (hT : 1 ≤ T) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K : Finset (Finset (Fin n))} (hK : IsCover K) {P : PMF (Path n T)} (hP : IsFair K P)
    {h : Path n T → Fin n → Fin T → ℝ} (hh : IsTrader h) :
    expect P (fun x => profit c (h x) x) ≤ T * optimum c K := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨R, h1, h2, h3⟩ := profit_bound hT c hc P (rowsUniform_of_isFair hK hP) h hh
  have h4 : ∑ i, curve (c i) (R i) ≤ optimum c K := by
    refine (optimum_isGreatest hc K).2 ⟨R, h1, h2.trans ?_, rfl⟩
    rw [div_le_iff₀ hT0]
    exact deficit_le_maxSize hP
  have h5 : expect P (fun x => profit c (h x) x) ≤ ∑ i, T * curve (c i) (R i) := by
    unfold profit
    rw [expect_sum]
    exact Finset.sum_le_sum fun i _ => h3 i
  rw [← Finset.mul_sum] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left h4 hT0.le)

/-- Moving a vector of information rates into the open region of `exists_good_market`. This takes
the place of the shrinking in the first paragraph of Section 7 of the written proof. For a budget
`B ≥ 1`, the new rates are positive and strictly below the thresholds, their sum is strictly below
`B`, and the total curve value falls by at most `ε`. -/
theorem exists_interior {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {R : Fin n → ℝ}
    (hR : ∀ i, 0 ≤ R i) {B : ℝ} (hB : 1 ≤ B) (hsum : ∑ i, R i ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ R' : Fin n → ℝ, (∀ i, R' i ∈ Set.Ioo 0 (threshold (c i))) ∧ ∑ i, R' i < B ∧
      ∑ i, curve (c i) (R i) - ε ≤ ∑ i, curve (c i) (R' i) := by
  set V : ℝ := ∑ i, curve (c i) (R i) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => curve_nonneg _ _ (hc i) (hR i)
  set l : ℝ := min (1 / 2) (ε / (V + 1)) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlV : l * V ≤ ε := by
    have h1 := min_le_right (1 / 2) (ε / (V + 1))
    rw [← hl, le_div_iff₀ (by positivity)] at h1
    nlinarith
  set s : Fin n → ℝ := fun i => threshold (c i) / (n + 1) with hs
  have hr := fun i => threshold_mem (c i)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs0 : ∀ i, 0 < s i := fun i => div_pos (hr i).1 hn1
  have hs1 : ∀ i, s i < threshold (c i) := fun i => by
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    exact div_lt_self (hr i).1 (by linarith)
  have hssum : ∑ i, s i < 1 := by
    have h1 : ∑ i, s i ≤ ∑ _i : Fin n, 1 / ((n : ℝ) + 1) := Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (hr i).2 hn1.le
    refine h1.trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_lt_one hn1]
    linarith
  refine ⟨fun i => (1 - l) * min (R i) (threshold (c i)) + l * s i, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 : 0 ≤ (1 - l) * min (R i) (threshold (c i)) :=
      mul_nonneg (by linarith) (le_min (hR i) (hr i).1.le)
    have h2 := mul_pos hl0 (hs0 i)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (min_le_right (R i) (threshold (c i)))
      (show 0 ≤ 1 - l by linarith)
    have h2 := mul_lt_mul_of_pos_left (hs1 i) hl0
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i, min (R i) (threshold (c i)) ≤ B :=
      (Finset.sum_le_sum fun i _ => min_le_left _ _).trans hsum
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - l by linarith)
    have h3 := mul_lt_mul_of_pos_left hssum hl0
    have h4 := mul_le_mul_of_nonneg_left hB hl0.le
    linarith
  · have h1 : ∀ i, (1 - l) * curve (c i) (R i) ≤
        curve (c i) ((1 - l) * min (R i) (threshold (c i)) + l * s i) := by
      intro i
      have h2 := (curve_concaveOn (hc i)).2 (Set.mem_Ici.2 (le_min (hR i) (hr i).1.le))
        (Set.mem_Ici.2 (hs0 i).le) (show 0 ≤ 1 - l by linarith) hl0.le (by ring)
      simp only [smul_eq_mul] at h2
      have h3 : curve (c i) (min (R i) (threshold (c i))) = curve (c i) (R i) := by
        rcases le_total (R i) (threshold (c i)) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, curve_eq_level (hc i) le_rfl, curve_eq_level (hc i) h]
      have h4 := mul_nonneg hl0.le (curve_nonneg (c i) (s i) (hc i) (hs0 i).le)
      rw [h3] at h2
      linarith
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [← Finset.mul_sum, ← hV] at h2
    linarith

/-- The lower bound of Part B, for the value. -/
theorem value_ge {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {K : Finset (Finset (Fin n))}
    (hK : IsCover K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, T * (optimum c K - ε) ≤ value c K T := by
  obtain ⟨R, h1, h2, h3⟩ := (optimum_isGreatest hc K).1
  rcases (maxSize_le K).eq_or_lt with hκ | hκ
  · -- the information budget `n - κ` is zero
    have h0 : ∀ i, R i = 0 := by
      rw [hκ, sub_self] at h2
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (h1 i).1).1
        (le_antisymm h2 (Finset.sum_nonneg fun i _ => (h1 i).1))
      exact fun i => h4 i (Finset.mem_univ i)
    have hopt : optimum c K = 0 := by
      rw [h3]
      exact Finset.sum_eq_zero fun i _ => by rw [h0, curve_zero (hc i)]
    refine Eventually.of_forall fun T => ?_
    have h4 := le_value hc (isFair_uniformOn (T := T) K) isTrader_zero
    simp only [profit_zero, expect_const] at h4
    rw [hopt]
    refine le_trans ?_ h4
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg T) (by linarith)
  · have hB : (1 : ℝ) ≤ (n : ℝ) - maxSize K := by
      have : (maxSize K : ℝ) + 1 ≤ n := by exact_mod_cast hκ
      linarith
    obtain ⟨R', r1, r2, r3⟩ := exists_interior hc (fun i => (h1 i).1) hB h2
      (show 0 < ε / 2 by positivity)
    filter_upwards [exists_good_market hK hc r1 r2 (show 0 < ε / 2 by positivity)] with T hT
    obtain ⟨P, h, hP, hh, hprof, -⟩ := hT
    refine le_trans ?_ (hprof.trans (le_value hc hP hh))
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
    rw [h3]
    linarith

theorem value_le {n T : ℕ} (hT : 1 ≤ T) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K : Finset (Finset (Fin n))} (hK : IsCover K) : value c K T ≤ T * optimum c K := by
  refine csSup_le ⟨0, valueSet_nonempty c K T⟩ ?_
  rintro v ⟨P, h, hP, hh, rfl⟩
  exact expect_profit_le hT hc hK hP hh

/-- **Part B.** Let the costs be nonnegative and let `K` be a family of nonempty sets that covers
all stocks. The maximum that defines `V*` is attained, the value is at most `T V*` at every horizon
`T ≥ 1`, and the value divided by `T` tends to `V*`. The family enters `V*` only through the size of
its largest member. -/
theorem value_limit {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K) :
    IsGreatest (budgetTotals c ((n : ℝ) - maxSize K)) (optimum c K) ∧
      (∀ T : ℕ, 1 ≤ T → value c K T ≤ T * optimum c K) ∧
      Tendsto (fun T : ℕ => value c K T / T) atTop (𝓝 (optimum c K)) := by
  refine ⟨optimum_isGreatest hc K, fun T hT => value_le hT hc hK, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [value_ge hc hK (show 0 < (optimum c K - a) / 2 by linarith),
      eventually_ge_atTop 1] with T h1 hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [lt_div_iff₀ hT0]
    nlinarith
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_lt_iff₀ hT0]
    have := value_le hT hc hK
    nlinarith

end CausalTradingFairSubmarkets
