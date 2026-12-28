/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Code
public import CausalTradingFairSubmarkets.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The hindsight profit

This file proves `hindsight_level`. The hindsight profit is a maximum over a compact set and splits
into a sum over the stocks. For one stock its mean under fair ticks, divided by the horizon, tends
to `w_c`: the pathwise form of Lemma 4 gives the upper bound, because the bound for the scores holds
for every position path, and the codes of `exists_code` give the lower bound. This replaces Lemma 8
of the written proof.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

theorem continuous_held {T : ℕ} (t : ℕ) : Continuous fun g : Fin T → ℝ => held g t := by
  unfold held
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_stockProfit {T : ℕ} (c : ℝ) (x : Fin T → ℤˣ) :
    Continuous fun g : Fin T → ℝ => stockProfit c g x := by
  unfold stockProfit
  refine Continuous.sub (by fun_prop) (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun t _ => ((continuous_held _).sub (continuous_held _)).abs

/-- A best position path for one stock, chosen with knowledge of the whole tick path. -/
theorem exists_best {T : ℕ} (c : ℝ) (x : Fin T → ℤˣ) :
    ∃ g : Fin T → ℝ, (∀ t, |g t| ≤ 1) ∧ ∀ g' : Fin T → ℝ, (∀ t, |g' t| ≤ 1) →
      stockProfit c g' x ≤ stockProfit c g x := by
  have hD : IsCompact (Set.univ.pi fun _ : Fin T => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, hg, hmax⟩ := hD.exists_isMaxOn ⟨0, fun _ _ => by simp⟩
    (continuous_stockProfit c x).continuousOn
  exact ⟨g, fun t => abs_le.2 (hg t (Set.mem_univ t)), fun g' hg' =>
    hmax (show g' ∈ _ from fun t _ => abs_le.1 (hg' t))⟩

/-- A choice of the best position path for one stock. -/
noncomputable def best {T : ℕ} (c : ℝ) (x : Fin T → ℤˣ) : Fin T → ℝ := (exists_best c x).choose

theorem best_spec {T : ℕ} (c : ℝ) (x : Fin T → ℤˣ) : (∀ t, |best c x t| ≤ 1) ∧
    ∀ g : Fin T → ℝ, (∀ t, |g t| ≤ 1) → stockProfit c g x ≤ stockProfit c (best c x) x :=
  (exists_best c x).choose_spec

/-- The hindsight maximum is attained stock by stock. -/
theorem maxProfit_isGreatest {n T : ℕ} (c : Fin n → ℝ) (x : Path n T) :
    IsGreatest {v : ℝ | ∃ g : Fin n → Fin T → ℝ, IsPosition g ∧ v = profit c g x}
        (maxProfit c x) ∧
      maxProfit c x = ∑ i, stockProfit (c i) (best (c i) (x i)) (x i) := by
  have h : IsGreatest {v : ℝ | ∃ g : Fin n → Fin T → ℝ, IsPosition g ∧ v = profit c g x}
      (∑ i, stockProfit (c i) (best (c i) (x i)) (x i)) := by
    refine ⟨⟨fun i => best (c i) (x i), fun i t => (best_spec (c i) (x i)).1 t, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact Finset.sum_le_sum fun i _ => (best_spec (c i) (x i)).2 (g i) (hg i)
  have h1 : maxProfit c x = ∑ i, stockProfit (c i) (best (c i) (x i)) (x i) := h.csSup_eq
  exact ⟨h1 ▸ h, h1⟩

/-- The mean hindsight profit of one stock under fair ticks. -/
noncomputable def meanBest (c : ℝ) (T : ℕ) : ℝ :=
  (∑ y : Fin T → ℤˣ, stockProfit c (best c y) y) / 2 ^ T

theorem expect_maxProfit {n T : ℕ} (c : Fin n → ℝ) {P : PMF (Path n T)} (hP : RowsUniform P) :
    expect P (maxProfit c) = ∑ i, meanBest (c i) T := by
  have h1 : maxProfit c = fun x : Path n T =>
      ∑ i, stockProfit (c i) (best (c i) (x i)) (x i) :=
    funext fun x => (maxProfit_isGreatest c x).2
  rw [h1, expect_sum]
  exact Finset.sum_congr rfl fun i _ =>
    expect_row hP i fun y => stockProfit (c i) (best (c i) y) y

/-- The upper bound in Lemma 8 of the written proof, without an error term. -/
theorem meanBest_le {c : ℝ} (hc : 0 ≤ c) {T : ℕ} (hT : 1 ≤ T) :
    meanBest c T ≤ T * hindsightLevel c := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hP : RowsUniform (uniformOn (Path 1 T)) :=
    rowsUniform_of_isFair (K := {{0}}) ⟨by simp, fun i => ⟨{0}, by simp, by simp [Fin.fin_one_eq_zero i]⟩⟩
      (isFair_uniformOn _)
  rw [← curve_eq_level hc (threshold_mem c).2, ← div_le_iff₀' hT0]
  refine le_curve fun β hβ => ?_
  obtain ⟨d, h0, h1, h⟩ := expect_stockProfit_le hc hβ
  obtain ⟨-, hle, -, -⟩ := maxDepth_spec c β hc hβ
  obtain ⟨hM, hM0⟩ := base_facts hle
  have h2 := h (uniformOn (Path 1 T)) hP 0 (fun x => best c (x 0))
  rw [expect_row hP 0 (fun y => stockProfit c (best c y) y)] at h2
  have h3 : expect (uniformOn (Path 1 T)) (fun x => ∑ t : Fin T, score c β (maxDepth c β)
      (stateAt (maxDepth c β) d (extend (x 0)) t) (best c (x 0) t) (x 0 t)) ≤
        T * Real.log 2 := by
    refine (expect_mono _ (g := fun _ => T * Real.log 2) fun x => ?_).trans_eq (expect_const _ _)
    refine (Finset.sum_le_sum fun t _ => ?_).trans_eq
      (show ∑ _t : Fin T, Real.log 2 = T * Real.log 2 by simp)
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 h0 h1 (extend (x 0)) t
    exact score_le hβ hM hM0 g0 g1 ((best_spec c (x 0)).1 t) _
  rw [div_le_div_iff₀ hT0 hβ, meanBest]
  linarith

/-- The lower bound in Lemma 8 of the written proof. -/
theorem meanBest_ge {c : ℝ} (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, T * (hindsightLevel c - ε) ≤ meanBest c T := by
  have hr := threshold_mem c
  have hw : 0 ≤ hindsightLevel c := by
    rw [← curve_eq_level hc le_rfl]; exact curve_nonneg _ _ hc hr.1.le
  set l : ℝ := min (1 / 2) (ε / (2 * (hindsightLevel c + 1))) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlw : l * hindsightLevel c ≤ ε / 2 := by
    have h1 := min_le_right (1 / 2) (ε / (2 * (hindsightLevel c + 1)))
    rw [← hl, le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hR : (1 - l) * threshold c ∈ Set.Ioo 0 (threshold c) :=
    ⟨mul_pos (by linarith) hr.1, by nlinarith [hr.1]⟩
  have hW : (1 - l) * hindsightLevel c ≤ curve c ((1 - l) * threshold c) := by
    have h2 := (curve_concaveOn hc).2 (Set.mem_Ici.2 hr.1.le) (Set.mem_Ici.2 le_rfl)
      (show 0 ≤ 1 - l by linarith) hl0.le (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, curve_zero hc] at h2
    rwa [curve_eq_level hc le_rfl] at h2
  filter_upwards [exists_code hc hR (show 0 < ε / 2 by positivity)] with T hT
  obtain ⟨a, -, -, e, g, hg, h⟩ := hT
  rw [meanBest, le_div_iff₀ (by positivity)]
  have h1 : ∑ x : Fin T → ℤˣ, stockProfit c (g (e.symm x).1 x) x ≤
      ∑ y : Fin T → ℤˣ, stockProfit c (best c y) y :=
    Finset.sum_le_sum fun x _ => (best_spec c x).2 _ ((hg _).1 x)
  refine le_trans ?_ (h.trans h1)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
    (Nat.cast_nonneg T)) (by positivity)

theorem tendsto_meanBest {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T : ℕ => meanBest c T / T) atTop (𝓝 (hindsightLevel c)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [meanBest_ge hc (show 0 < (hindsightLevel c - a) / 2 by linarith),
      eventually_ge_atTop 1] with T h1 hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [lt_div_iff₀ hT0]
    nlinarith
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_lt_iff₀ hT0]
    have := meanBest_le hc hT
    nlinarith

/-- **Part D, hindsight level.** Let the costs be nonnegative and let `K` be a family of nonempty
sets that covers all stocks. The hindsight profit is a maximum over position paths. Its expectation
is the same number `A T` under all `K`-fair laws with horizon `T`, and `A T / T` tends to
`∑ i, w_{c i}`. -/
theorem hindsight_level {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K) :
    (∀ (T : ℕ) (x : Path n T),
        IsGreatest {v : ℝ | ∃ g : Fin n → Fin T → ℝ, IsPosition g ∧ v = profit c g x}
          (maxProfit c x)) ∧
      ∃ A : ℕ → ℝ,
        (∀ (T : ℕ) (P : PMF (Path n T)), IsFair K P → expect P (maxProfit c) = A T) ∧
        Tendsto (fun T : ℕ => A T / T) atTop (𝓝 (∑ i, hindsightLevel (c i))) := by
  refine ⟨fun T x => (maxProfit_isGreatest c x).1, fun T => ∑ i, meanBest (c i) T,
    fun T P hP => expect_maxProfit c (rowsUniform_of_isFair hK hP), ?_⟩
  simp only [Finset.sum_div]
  exact tendsto_finsetSum _ fun i _ => tendsto_meanBest (hc i)

end CausalTradingFairSubmarkets
