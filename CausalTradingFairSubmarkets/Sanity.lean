/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Main
public import CausalTradingFairSubmarkets.Market
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checks of the definitions and hypotheses in `Challenge.lean`

* Laws: independent fair coins are fair for every family. The law of three stocks on one tick whose
  third tick is the product of two fair coins is fair for all pairs and not for the triple.
* Trading: positions, the two end trades, a trader who uses yesterday's tick, and a position that
  looks at the current tick and is not a trader.
* Value: for nonnegative costs the set that defines the value is nonempty and bounded above. If the
  family also consists of nonempty sets that cover all stocks, the value is `0` on a single tick. The value is positive for two stocks without cost over two ticks,
  in a market where one stock repeats the other a tick later.
* The curve: explicit values at costs `0` and `1/2`.
* Witnesses for the hypotheses of each theorem in `Challenge.lean`, including five stocks at cost
  `1/2` with uniform rows, where the limiting gap to hindsight is `0`.
-/

@[expose] public section

open Filter Topology Asymptotics
open scoped ENNReal

namespace CausalTradingFairSubmarkets

/-! ### Families of stocks -/

/-- There are eight histories of three stocks on one tick. -/
theorem card_path_three_one : Fintype.card (Path 3 1) = 8 := by
  rw [card_path]; norm_num

/-- One stock has more than one history on one tick. -/
theorem card_path_one_one_ne : Fintype.card (Path 1 1) ≠ 1 := by
  rw [card_path]; norm_num

/-- For `1 ≤ k ≤ n` the sets of `k` stocks are nonempty and cover all stocks. -/
theorem isCover_allSets (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : IsCover (allSets n k) :=
  cover_allSets hk hkn

/-- A family that misses a stock is not a cover. -/
theorem not_isCover_missing : ¬ IsCover ({{0}} : Finset (Finset (Fin 2))) := by
  intro h
  obtain ⟨S, hS, hi⟩ := h.2 1
  rw [Finset.mem_singleton] at hS
  subst hS
  simp at hi

/-- A family that contains the empty set is not a cover. -/
theorem not_isCover_empty_member :
    ¬ IsCover ({∅, Finset.univ} : Finset (Finset (Fin 2))) := by
  intro h
  simpa using h.1 ∅ (by simp)

/-- There are three pairs of three stocks. -/
theorem card_allSets_three_two : (allSets 3 2).card = 3 := by
  simp [allSets]

/-- A single stock is not a pair. -/
theorem singleton_notMem_allSets : ¬ ({0} : Finset (Fin 3)) ∈ allSets 3 2 := by
  simp [allSets]

/-- For `k ≤ n` the largest member of the family of all sets of `k` stocks has size `k`. -/
theorem maxSize_allSets (n k : ℕ) (hkn : k ≤ n) : maxSize (allSets n k) = k :=
  maxSize_powersetCard hkn

/-- The maximum takes the largest member, not the smallest. -/
theorem maxSize_ne_one : maxSize ({{0}, {0, 1}} : Finset (Finset (Fin 2))) ≠ 1 := by
  decide

/-! ### Laws -/

/-- Independent fair coins are fair for every family of sets of stocks. -/
theorem uniform_isFair (n T : ℕ) (K : Finset (Finset (Fin n))) :
    IsFair K (uniformOn (Path n T)) :=
  isFair_uniformOn K

/-- The constant history is not a fair law. -/
theorem not_isFair_pure : ¬ IsFair (allSets 1 1) (PMF.pure (1 : Path 1 1)) := by
  intro h
  have h1 := h {0} (by simp [allSets]) (fun _ => 1)
  rw [PMF.pure_map] at h1
  have h2 : (fun i : ({0} : Finset (Fin 1)) => (1 : Path 1 1) i) = fun _ => 1 := rfl
  rw [h2, PMF.pure_apply_self] at h1
  have h3 := congrArg ENNReal.toReal h1
  norm_num at h3

/-- Three ticks: two coins and their product. -/
def productHom : (Fin 2 → ℤˣ) →* Path 3 1 where
  toFun g := fun i _ => ![g 0, g 1, g 0 * g 1] i
  map_one' := by
    funext i t
    fin_cases i <;> simp
  map_mul' a b := by
    funext i t
    fin_cases i <;> simp [mul_mul_mul_comm]

/-- Two fair coins and their product: every pair of the three stocks is fair. -/
theorem product_pairs_fair : IsFair (allSets 3 2) ((uniformOn (Fin 2 → ℤˣ)).map productHom) := by
  refine isFair_map_hom productHom _ fun S hS y => ?_
  have key : ∀ (a : Fin 3) (z : Fin 3 → ℤˣ),
      ∃ g : Fin 2 → ℤˣ, ∀ i, i ≠ a → ![g 0, g 1, g 0 * g 1] i = z i := by decide
  have hc : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
  obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
    by_contra h
    push Not at h
    have : S = Finset.univ := Finset.eq_univ_iff_forall.2 h
    simp [this] at hc
  obtain ⟨g, hg⟩ := key a fun i => if hi : i ∈ S then y ⟨i, hi⟩ 0 else 1
  refine ⟨g, fun i => funext fun t => ?_⟩
  have h1 := hg i (fun h => ha (h ▸ i.2))
  have ht : t = 0 := Subsingleton.elim _ _
  subst ht
  rw [dite_eq_left i.2] at h1
  exact h1

/-- Two fair coins and their product: the three stocks together are not fair. -/
theorem product_triple_not_fair :
    ¬ IsFair (allSets 3 3) ((uniformOn (Fin 2 → ℤˣ)).map productHom) := by
  intro h
  have h1 := h Finset.univ (by simp [allSets]) (fun i _ => ![1, 1, -1] i.1)
  rw [PMF.map_comp] at h1
  have h2 : ((uniformOn (Fin 2 → ℤˣ)).map
      ((fun (x : Path 3 1) (i : (Finset.univ : Finset (Fin 3))) => x i) ∘ productHom))
        (fun i _ => ![1, 1, -1] i.1) = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨g, -, hg⟩
    have e0 := congrFun (congrFun hg ⟨0, Finset.mem_univ _⟩) 0
    have e1 := congrFun (congrFun hg ⟨1, Finset.mem_univ _⟩) 0
    have e2 := congrFun (congrFun hg ⟨2, Finset.mem_univ _⟩) 0
    simp [productHom] at e0 e1 e2
    rw [e0, e1] at e2
    exact absurd e2 (by decide)
  rw [h2] at h1
  have h3 := congrArg ENNReal.toReal h1
  norm_num at h3

/-- Every row of a fair law is uniform when the family covers all stocks. -/
theorem rowsUniform_of_fair {n T : ℕ} (K : Finset (Finset (Fin n))) (hK : IsCover K)
    (P : PMF (Path n T)) (hP : IsFair K P) : RowsUniform P :=
  rowsUniform_of_isFair hK hP

/-- The constant history does not have uniform rows. -/
theorem not_rowsUniform_pure : ¬ RowsUniform (PMF.pure (1 : Path 1 1)) := by
  intro h
  have h1 := h 0 1
  rw [PMF.pure_map] at h1
  have h2 : (1 : Path 1 1) 0 = 1 := rfl
  rw [h2, PMF.pure_apply_self] at h1
  have h3 := congrArg ENNReal.toReal h1
  norm_num at h3

/-- The expectation under a point mass is the value at the point. -/
theorem expect_pure {n T : ℕ} (x : Path n T) (f : Path n T → ℝ) :
    expect (PMF.pure x) f = f x := by
  classical
  rw [expect, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [PMF.pure_apply_of_ne _ _ hy]
  · simp

/-- The expectation of the constant `1` is not `0`. -/
theorem expect_one_ne_zero (P : PMF (Path 1 1)) : expect P (fun _ => 1) ≠ 0 := by
  rw [expect_const]; exact one_ne_zero

/-- Independent fair coins have no entropy deficit. -/
theorem deficit_uniform (n T : ℕ) : deficit (uniformOn (Path n T)) = 0 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h : ∀ x : Path n T, ((uniformOn (Path n T)) x).toReal = ((2 : ℝ) ^ (n * T))⁻¹ := by
    intro x
    show (((Fintype.card (Path n T) : ℕ) : ℝ≥0∞)⁻¹).toReal = _
    rw [card_path]
    simp
  simp only [deficit, h, Finset.sum_const, Finset.card_univ, card_path, Real.negMulLog,
    Real.log_inv, Real.log_pow, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The deficit always lies between `0` and `n * T`. -/
theorem deficit_mem {n T : ℕ} (P : PMF (Path n T)) :
    deficit P ∈ Set.Icc (0 : ℝ) ((n : ℝ) * T) :=
  ⟨deficit_nonneg P, deficit_le P⟩

/-- A deterministic history has the largest possible deficit. -/
theorem deficit_pure {n T : ℕ} (x : Path n T) : deficit (PMF.pure x) = (n : ℝ) * T := by
  classical
  have h : ∀ y : Path n T, Real.negMulLog ((PMF.pure x) y).toReal = 0 := by
    intro y
    rw [PMF.pure_apply]
    split_ifs <;> simp
  simp only [deficit, h, Finset.sum_const_zero, zero_div, sub_zero]

/-- The deficit of a deterministic history of one stock on one tick is not `0`. -/
theorem deficit_pure_ne_zero : deficit (PMF.pure (1 : Path 1 1)) ≠ 0 := by
  rw [deficit_pure]; norm_num

/-! ### Trading -/



/-- The trader starts and ends without a position. -/
theorem held_ends {T : ℕ} (g : Fin T → ℝ) : held g 0 = 0 ∧ held g (T + 1) = 0 := by
  simp [held]

/-- The position during the only tick is not lost. -/
theorem held_one_ne_zero : held (fun _ : Fin 1 => (1 : ℝ)) 1 ≠ 0 := by
  simp [held]

/-- Holding one unit through one rising tick earns `1` and pays for the opening and the closing
trade. -/
theorem stockProfit_one_tick (c : ℝ) :
    stockProfit c (fun _ : Fin 1 => 1) (fun _ => 1) = 1 - 2 * c := by
  simp [stockProfit, held, Finset.sum_range_succ]
  ring

/-- Turning from `1` to `-1` between two ticks costs `2c`, besides the two end trades. -/
theorem stockProfit_reversal (c : ℝ) :
    stockProfit c ![1, -1] ![1, -1] = 2 - 4 * c := by
  simp [stockProfit, held, Finset.sum_range_succ, Fin.sum_univ_two]
  norm_num
  ring

/-- The two end trades are charged. -/
theorem stockProfit_ne_gross : stockProfit 1 (fun _ : Fin 1 => 1) (fun _ => 1) ≠ 1 := by
  rw [stockProfit_one_tick]; norm_num

/-- The total profit adds the stocks, each with its own cost. -/
theorem profit_two_stocks (a b : ℝ) :
    profit ![a, b] (fun _ (_ : Fin 1) => 1) (fun _ _ => 1) = (1 - 2 * a) + (1 - 2 * b) := by
  simp only [profit, Fin.sum_univ_two, stockProfit_one_tick]
  simp

/-- The total profit is not the profit in a single stock. -/
theorem profit_two_stocks_ne :
    profit (fun _ : Fin 2 => 0) (fun _ (_ : Fin 1) => 1) (fun _ _ => 1) ≠ 1 := by
  simp only [profit, Fin.sum_univ_two, stockProfit_one_tick]
  norm_num

/-- One unit long in every stock is a position path. -/
theorem isPosition_one (n T : ℕ) : IsPosition (fun (_ : Fin n) (_ : Fin T) => (1 : ℝ)) := by
  intro i t
  simp

/-- Two units exceed the position limit. -/
theorem not_isPosition_two : ¬ IsPosition (fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) := by
  intro h
  have := h 0 0
  norm_num at this

/-- Two stocks and two ticks: hold in the second stock the first stock's previous tick. -/
noncomputable def followFirst (x : Path 2 2) : Fin 2 → Fin 2 → ℝ :=
  ![0, ![0, ((x 0 0 : ℤ) : ℝ)]]

/-- Using yesterday's tick of another stock is allowed. -/
theorem followFirst_isTrader : IsTrader followFirst := by
  refine ⟨fun x i t => ?_, fun t x y hxy i => ?_⟩
  · fin_cases i <;> fin_cases t <;> simp [followFirst, abs_tick]
  · fin_cases i <;> fin_cases t <;> simp [followFirst]
    have := hxy 0 0 (by decide)
    rw [this]

/-- Using the current tick is not allowed. -/
theorem not_isTrader_current :
    ¬ IsTrader (fun (x : Path 1 1) i t => ((x i t : ℤ) : ℝ)) := by
  intro h
  have h1 := h.2 0 1 (-1) (fun i s hs => absurd hs (by simp)) 0
  norm_num at h1

/-! ### Values -/

/-- The value is the supremum of a set that contains `0` and is bounded above. -/
theorem value_wellDefined {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (T : ℕ) :
    IsLUB {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧ v = expect P (fun x => profit c (h x) x)} (value c K T) :=
  isLUB_csSup ⟨0, valueSet_nonempty c K T⟩ (valueSet_bddAbove hc K T)

/-- Two stocks and two ticks: the second stock repeats the first one a tick later. -/
def lagHom : (Fin 3 → ℤˣ) →* Path 2 2 where
  toFun g := ![![g 0, g 1], ![g 2, g 0]]
  map_one' := by
    funext i t
    fin_cases i <;> fin_cases t <;> rfl
  map_mul' a b := by
    funext i t
    fin_cases i <;> fin_cases t <;> rfl

/-- Each of the two stocks in the lagged market is fair on its own. -/
theorem lag_isFair : IsFair (allSets 2 1) ((uniformOn (Fin 3 → ℤˣ)).map lagHom) := by
  refine isFair_map_hom lagHom _ fun S hS => ?_
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hS).2
  intro y
  have hi : ∀ i : ({a} : Finset (Fin 2)), i = ⟨a, by simp⟩ := fun i =>
    Subtype.ext (Finset.mem_singleton.1 i.2)
  fin_cases a
  · refine ⟨![y ⟨0, by simp⟩ 0, y ⟨0, by simp⟩ 1, 1], fun i => funext fun t => ?_⟩
    rw [hi i]
    fin_cases t <;> rfl
  · refine ⟨![y ⟨1, by simp⟩ 1, 1, y ⟨1, by simp⟩ 0], fun i => funext fun t => ?_⟩
    rw [hi i]
    fin_cases t <;> rfl

/-- Two individually fair stocks can be traded at a profit: without cost the value over two ticks is
at least `1`. -/
theorem one_le_value_lag : 1 ≤ value (fun _ : Fin 2 => 0) (allSets 2 1) 2 := by
  refine le_of_eq_of_le ?_ (le_value (fun _ => le_rfl) lag_isFair followFirst_isTrader)
  rw [expect, sum_map_mul]
  have h : ∀ g : Fin 3 → ℤˣ,
      profit (fun _ => 0) (followFirst (lagHom g)) (lagHom g) = 1 := by
    intro g
    have hu : ((g 0 : ℤ) : ℝ) * ((g 0 : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (g 0) with h | h <;> simp [h]
    simp [profit, stockProfit, followFirst, lagHom, Fin.sum_univ_two, hu]
  simp only [h, mul_one, sum_toReal]

/-- The value is not always `0`. -/
theorem value_lag_ne_zero : value (fun _ : Fin 2 => 0) (allSets 2 1) 2 ≠ 0 := by
  have := one_le_value_lag
  intro h
  linarith

/-- On a single tick nothing is known in advance, and the value is `0` for every cover and all
nonnegative costs. -/
theorem value_one_tick {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K) : value c K 1 = 0 := by
  refine le_antisymm (csSup_le ⟨0, valueSet_nonempty c K 1⟩ ?_)
    (le_csSup (valueSet_bddAbove hc K 1) (valueSet_nonempty c K 1))
  rintro _ ⟨P, h, hP, hh, rfl⟩
  have hR := rowsUniform_of_isFair hK hP
  have hconst : ∀ x, h x = h 1 := fun x => funext fun i => funext fun t =>
    hh.2 t x 1 (fun _ s hs => by omega) i
  simp only [hconst, profit]
  rw [expect_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [expect_row hR i (fun y => stockProfit (c i) (h 1 i) y)]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have hneg : ∑ y : Fin 1 → ℤˣ, stockProfit (c i) (h 1 i) (-y) =
      ∑ y : Fin 1 → ℤˣ, stockProfit (c i) (h 1 i) y :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  have hpair : ∀ y : Fin 1 → ℤˣ,
      stockProfit (c i) (h 1 i) y + stockProfit (c i) (h 1 i) (-y) ≤ 0 := by
    intro y
    have h2 : 0 ≤ c i * ∑ t ∈ Finset.range (1 + 1), |held (h 1 i) (t + 1) - held (h 1 i) t| :=
      mul_nonneg (hc i) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    simp only [stockProfit, Pi.neg_apply, Units.val_neg, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib]
    linarith
  have hsum := Finset.sum_nonpos fun (y : Fin 1 → ℤˣ) (_ : y ∈ Finset.univ) => hpair y
  rw [Finset.sum_add_distrib, hneg] at hsum
  linarith

/-- Without cost, hindsight earns `1` on every tick of every stock. -/
theorem maxProfit_zero_cost {n T : ℕ} (x : Path n T) :
    maxProfit (fun _ => 0) x = (n : ℝ) * T := by
  refine le_antisymm (csSup_le ⟨0, 0, fun _ _ => by simp, (profit_zero _ x).symm⟩ ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact profit_le (fun _ => le_rfl) hg x
  · refine le_of_eq_of_le ?_ (profit_le_maxProfit (fun _ => le_rfl)
      (g := fun i t => ((x i t : ℤ) : ℝ)) (fun i t => (abs_tick _).le) x)
    have hu : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
      intro u
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    simp [profit, stockProfit, hu]

/-- Hindsight earns something on a single costless tick. -/
theorem maxProfit_ne_zero (x : Path 1 1) : maxProfit (fun _ => 0) x ≠ 0 := by
  rw [maxProfit_zero_cost]; norm_num

/-- Staying flat without cost loses the whole hindsight profit. -/
theorem regret_flat {n T : ℕ} (P : PMF (Path n T)) :
    regret (fun _ => 0) P (fun _ => 0) = (n : ℝ) * T := by
  simp only [regret, maxProfit_zero_cost, profit_zero, sub_zero]
  exact expect_const P _

/-- The gap to hindsight of a flat trader is not `0`. -/
theorem regret_flat_ne_zero (P : PMF (Path 1 1)) : regret (fun _ => 0) P (fun _ => 0) ≠ 0 := by
  rw [regret_flat]; norm_num

/-- The infimum in the statement on the gap to hindsight is over a nonempty set of nonnegative
numbers. -/
theorem gapSet_wellDefined {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (T : ℕ) :
    IsGLB {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧ v = regret c P h / T}
      (sInf {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
        IsFair K P ∧ IsTrader h ∧ v = regret c P h / T}) := by
  refine isGLB_csInf ⟨_, uniformOn (Path n T), fun _ => 0, isFair_uniformOn K, isTrader_zero, rfl⟩
    ⟨0, ?_⟩
  rintro _ ⟨P, h, -, hh, rfl⟩
  exact div_nonneg (regret_nonneg hc P hh) (Nat.cast_nonneg _)

/-! ### The one-stock curve -/

/-- The integers `⌊2c⌋ + 1` at the costs `0`, `1/4`, `1/2`, `3/4`. -/
theorem baseDepth_values :
    baseDepth 0 = 1 ∧ baseDepth (1 / 4) = 1 ∧ baseDepth (1 / 2) = 2 ∧ baseDepth (3 / 4) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [baseDepth, Nat.floor_eq_iff]

/-- At an integer value of `2c` the integer `m` is the next one. -/
theorem baseDepth_half_ne_one : baseDepth (1 / 2) ≠ 1 := by
  rw [baseDepth_half]; norm_num

/-- `cosh 2` exceeds `3/2`. -/
private theorem cosh_two_gt : 3 / 2 < Real.cosh 2 := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp (2 : ℝ), Real.exp_pos (-2 : ℝ)]

/-- `M_{1/2}(2) = 2`. -/
theorem maxDepth_half_two : maxDepth (1 / 2) 2 = 2 :=
  maxDepth_half 2 two_pos cosh_two_gt

/-- The integer `M_{1/2}(2)` is not `1`. -/
theorem maxDepth_half_two_ne : maxDepth (1 / 2) 2 ≠ 1 := by
  rw [maxDepth_half_two]; norm_num

/-- `S_1(β) = 0` without cost. -/
theorem logRatio_zero_one (β : ℝ) (hβ : 0 < β) : logRatio 0 1 β = 0 := by
  simp [logRatio, (Real.sinh_pos_iff.2 hβ).ne']

/-- `S_2(1)` is not `0` without cost. -/
theorem logRatio_zero_two_ne : logRatio 0 2 1 ≠ 0 := by
  have h := (maxDepth_spec 0 1 le_rfl one_pos).2.2.2
  rw [(psi_zero_cost 1 one_pos).1] at h
  exact h.ne'

/-- `ψ_c` is positive, hence not `0`, at every `β > 0`. -/
theorem psi_ne_zero (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) : psi c β ≠ 0 :=
  (psi_pos c β hc hβ).ne'

/-- `ψ_{1/2}(2)` in closed form. -/
theorem psi_half_two : psi (1 / 2) 2 = Real.log (2 * Real.cosh 2 / 3) / 2 + Real.log 2 / 3 :=
  psi_half 2 two_pos cosh_two_gt

/-- For `c ≥ 0` and `R ≥ 0` the number `W_c(R)` is the infimum of a nonempty set of nonnegative
numbers. -/
theorem curve_wellDefined (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    IsGLB ((fun β : ℝ => (R * Real.log 2 + psi c β) / β) '' Set.Ioi 0) (curve c R) :=
  isGLB_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ioi.2 one_pos)⟩ (curve_bddBelow c R hc hR)

/-- At cost `1/2` the curve equals `1/2` on `[4/5, 1]`. -/
theorem curve_half_plateau (R : ℝ) (hR : R ∈ Set.Icc (4 / 5 : ℝ) 1) : curve (1 / 2) R = 1 / 2 :=
  curve_half R hR

/-- The curve does not vanish at full information. -/
theorem curve_half_one_ne_zero : curve (1 / 2) 1 ≠ 0 := by
  rw [curve_half 1 (by norm_num)]; norm_num

/-- The threshold without cost is `1`. -/
theorem threshold_zero : threshold 0 = 1 := by
  have h : (1 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 2⁻¹ := by norm_num
  rw [threshold, baseDepth_values.1, h, Real.binEntropy_two_inv,
    div_self (Real.log_pos one_lt_two).ne']
  norm_num

/-- The threshold at cost `1/2` lies strictly between `0` and `4/5`. -/
theorem threshold_half_mem : threshold (1 / 2) ∈ Set.Ioo (0 : ℝ) (4 / 5) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 < Real.binEntropy (1 / (((2 : ℕ) : ℝ) + 1)) :=
    Real.binEntropy_pos (by norm_num) (by norm_num)
  have h2 : Real.binEntropy (1 / (((2 : ℕ) : ℝ) + 1)) / Real.log 2 ≤ 1 :=
    (div_le_one hl).2 Real.binEntropy_le_log_two
  have h3 := div_pos h1 hl
  rw [threshold, baseDepth_half]
  constructor
  · positivity
  · push_cast at h2 ⊢
    linarith

/-- At cost `1/2`, less than full information is enough for the hindsight level. -/
theorem threshold_half_ne_one : threshold (1 / 2) ≠ 1 := by
  have := threshold_half_mem.2
  intro h
  rw [h] at this
  norm_num at this

/-- The hindsight levels at the costs `0`, `1/4`, `1/2`, `3/4`. -/
theorem hindsightLevel_values :
    hindsightLevel 0 = 1 ∧ hindsightLevel (1 / 4) = 3 / 4 ∧ hindsightLevel (1 / 2) = 1 / 2 ∧
      hindsightLevel (3 / 4) = 5 / 12 := by
  obtain ⟨h1, h2, h3, h4⟩ := baseDepth_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hindsightLevel, h1]; norm_num
  · rw [hindsightLevel, h2]; norm_num
  · rw [hindsightLevel, h3]; norm_num
  · rw [hindsightLevel, h4]; norm_num

/-- The hindsight level falls when there is a cost. -/
theorem hindsightLevel_ne_one : hindsightLevel (3 / 4) ≠ 1 := by
  rw [hindsightLevel_values.2.2.2]; norm_num

/-- Five stocks at cost `1/2` with total budget `4`: the budget `4/5` for each stock gives the total
`5/2`. -/
theorem budgetTotals_half : 5 / 2 ∈ budgetTotals (fun _ : Fin 5 => 1 / 2) 4 := by
  refine ⟨fun _ => 4 / 5, fun _ => by norm_num, by norm_num, ?_⟩
  simp only [curve_half (4 / 5) (by norm_num)]
  norm_num

/-- Totals are never negative. -/
theorem budgetTotals_neg_one : ¬ (-1 : ℝ) ∈ budgetTotals (fun _ : Fin 5 => 1 / 2) 4 := by
  rintro ⟨R, hR, -, h⟩
  have : 0 ≤ ∑ i, curve (1 / 2) (R i) :=
    Finset.sum_nonneg fun i _ => curve_nonneg _ _ (by norm_num) (hR i).1
  linarith

/-- Five stocks at cost `1/2` whose rows are uniform: the optimum `V*` is `5/2`. -/
theorem optimum_half : optimum (fun _ : Fin 5 => 1 / 2) (allSets 5 1) = 5 / 2 := by
  have hB : ((5 : ℕ) : ℝ) - (maxSize (allSets 5 1) : ℝ) = 4 := by
    rw [maxSize_allSets 5 1 (by norm_num)]; norm_num
  rw [optimum, hB]
  refine IsGreatest.csSup_eq ⟨budgetTotals_half, ?_⟩
  rintro _ ⟨R, hR, -, rfl⟩
  have : ∑ i, curve (1 / 2) (R i) ≤ ∑ _i : Fin 5, (1 / 2 : ℝ) :=
    Finset.sum_le_sum fun i _ => curve_half_le _ (hR i)
  refine this.trans (le_of_eq ?_)
  norm_num

/-- The optimum is not `0` in this example. -/
theorem optimum_half_ne_zero : optimum (fun _ : Fin 5 => 1 / 2) (allSets 5 1) ≠ 0 := by
  rw [optimum_half]; norm_num

/-! ### Witnesses for the hypotheses -/

/-- Hypotheses of `fair_submarkets_synthesis`: three stocks, all pairs, cost `3/4`. -/
theorem fair_submarkets_synthesis_witness :
    ∃ (n k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (c : ℝ) (_ : 0 ≤ c), True :=
  ⟨3, 2, by norm_num, by norm_num, 3 / 4, by norm_num, trivial⟩

/-- Inner hypotheses of `fair_submarkets_synthesis`: a budget from the threshold on, and a sequence
of pairwise fair laws of three stocks. -/
theorem fair_submarkets_synthesis_inner_witness :
    (∃ R : ℝ, R ∈ Set.Icc (threshold (1 / 2)) 1) ∧
      ∃ P : ∀ T : ℕ, PMF (Path 3 T), ∀ T, IsFair (allSets 3 2) (P T) :=
  ⟨⟨4 / 5, threshold_half_mem.2.le, by norm_num⟩,
    fun T => uniformOn (Path 3 T), fun _ => isFair_uniformOn _⟩

/-- Hypotheses of `maxDepth_spec`. -/
theorem maxDepth_spec_witness : ∃ (c β : ℝ) (_ : 0 ≤ c) (_ : 0 < β), True :=
  ⟨3 / 4, 1, by norm_num, one_pos, trivial⟩

/-- Hypothesis of `psi_zero_cost`. -/
theorem psi_zero_cost_witness : ∃ (β : ℝ) (_ : 0 < β), True :=
  ⟨1, one_pos, trivial⟩

/-- Hypotheses of `profit_bound`: the lagged market and the trader who follows the first stock. -/
theorem profit_bound_witness :
    ∃ (n T : ℕ) (_ : 1 ≤ T) (c : Fin n → ℝ) (_ : ∀ i, 0 ≤ c i) (P : PMF (Path n T))
      (_ : RowsUniform P) (h : Path n T → Fin n → Fin T → ℝ) (_ : IsTrader h), True :=
  ⟨2, 2, by norm_num, fun _ => 1 / 4, fun _ => by norm_num, _,
    rowsUniform_of_isFair (isCover_allSets 2 1 le_rfl (by norm_num)) lag_isFair,
    followFirst, followFirst_isTrader, trivial⟩

/-- Hypotheses of `profit_bound_equal_costs`: the same market and trader. -/
theorem profit_bound_equal_costs_witness :
    ∃ (n T : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ T) (c : ℝ) (_ : 0 ≤ c) (P : PMF (Path n T))
      (_ : RowsUniform P) (h : Path n T → Fin n → Fin T → ℝ) (_ : IsTrader h), True :=
  ⟨2, 2, by norm_num, by norm_num, 1 / 4, by norm_num, _,
    rowsUniform_of_isFair (isCover_allSets 2 1 le_rfl (by norm_num)) lag_isFair,
    followFirst, followFirst_isTrader, trivial⟩

/-- Hypotheses of `value_limit`: unequal costs and a family with members of different sizes. -/
theorem value_limit_witness :
    ∃ (n : ℕ) (c : Fin n → ℝ) (_ : ∀ i, 0 ≤ c i) (K : Finset (Finset (Fin n))) (_ : IsCover K),
      True := by
  refine ⟨3, ![0, 1 / 2, 1], fun i => ?_, {{0, 1}, {2}}, ⟨by decide, by decide⟩, trivial⟩
  fin_cases i <;> norm_num

/-- Hypothesis of `curve_shape`. -/
theorem curve_shape_witness : ∃ (c : ℝ) (_ : 0 ≤ c), True :=
  ⟨1 / 2, by norm_num, trivial⟩

/-- Hypotheses of `curve_parametric` with a positive cost. -/
theorem curve_parametric_witness :
    ∃ (c : ℝ) (_ : 0 ≤ c) (R : ℝ) (_ : R ∈ Set.Ioo 0 (threshold c)), True :=
  ⟨1 / 2, by norm_num, threshold (1 / 2) / 2,
    ⟨by linarith [threshold_half_mem.1], by linarith [threshold_half_mem.1]⟩, trivial⟩

/-- Inner hypotheses of `curve_parametric`: without cost, `β = 1` solves the equation for a budget
strictly between `0` and the threshold. -/
theorem curve_parametric_inner_witness :
    ∃ (c : ℝ) (_ : 0 ≤ c) (R : ℝ) (_ : R ∈ Set.Ioo 0 (threshold c)) (β : ℝ) (_ : 0 < β)
      (_ : R * Real.log 2 = β * deriv (psi c) β - psi c β), True := by
  have hl : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcp : 0 < Real.cosh 1 := Real.cosh_pos 1
  have he1 : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hen : 0 < Real.exp (-1) := Real.exp_pos _
  have hn1 : Real.exp (-1) < 0.368 := by nlinarith
  have hn2 : 0.367 < Real.exp (-1) := by nlinarith
  have hc1 : 1.54 < Real.cosh 1 := by rw [Real.cosh_eq]; linarith
  have hc2 : Real.cosh 1 < 1.55 := by rw [Real.cosh_eq]; linarith
  have hs1 : 1.17 < Real.sinh 1 := by rw [Real.sinh_eq]; linarith
  have hs2 : Real.sinh 1 < 1.18 := by rw [Real.sinh_eq]; linarith
  have ht1 : 0.7 < Real.sinh 1 / Real.cosh 1 := (lt_div_iff₀ hcp).2 (by linarith)
  have ht2 : Real.sinh 1 / Real.cosh 1 < 0.8 := (div_lt_iff₀ hcp).2 (by linarith)
  have hlog1 : Real.log (Real.cosh 1) ≤ 0.55 := by
    linarith [Real.log_le_sub_one_of_pos hcp]
  have hlog2 : 0.3 ≤ Real.log (Real.cosh 1) := by
    have h := Real.one_sub_inv_le_log_of_pos hcp
    have h2 : (Real.cosh 1)⁻¹ ≤ 0.7 := by
      rw [inv_le_comm₀ hcp (by norm_num)]
      norm_num
      linarith
    linarith
  have hd : deriv (psi 0) 1 = Real.sinh 1 / Real.cosh 1 := by
    have h : psi 0 =ᶠ[𝓝 1] fun β => Real.log (Real.cosh β) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with β hβ
      exact (psi_zero_cost β hβ).2
    rw [h.deriv_eq]
    exact ((Real.hasDerivAt_cosh 1).log hcp.ne').deriv
  have hp : psi 0 1 = Real.log (Real.cosh 1) := (psi_zero_cost 1 one_pos).2
  refine ⟨0, le_rfl, (Real.sinh 1 / Real.cosh 1 - Real.log (Real.cosh 1)) / Real.log 2, ⟨?_, ?_⟩,
    1, one_pos, ?_, trivial⟩
  · exact div_pos (by linarith) (by linarith)
  · rw [threshold_zero, div_lt_one (by linarith)]
    linarith
  · rw [hd, hp, div_mul_cancel₀ _ (by linarith)]
    ring

/-- Hypothesis of `maxDepth_breakpoints`. -/
theorem maxDepth_breakpoints_witness : ∃ (c : ℝ) (_ : 0 < c), True :=
  ⟨1 / 2, by norm_num, trivial⟩

/-- Hypothesis of `curve_small_information`. -/
theorem curve_small_information_witness : ∃ (c : ℝ) (_ : 0 ≤ c), True :=
  ⟨3 / 4, by norm_num, trivial⟩

/-- Hypotheses of `hindsight_level`, together with a fair law. -/
theorem hindsight_level_witness :
    ∃ (n : ℕ) (c : Fin n → ℝ) (_ : ∀ i, 0 ≤ c i) (K : Finset (Finset (Fin n))) (_ : IsCover K)
      (T : ℕ) (P : PMF (Path n T)) (_ : IsFair K P), True :=
  ⟨3, fun _ => 3 / 4, fun _ => by norm_num, allSets 3 2, isCover_allSets 3 2 (by norm_num)
    (by norm_num), 1, _, product_pairs_fair, trivial⟩

/-- Hypotheses of `hindsight_gap`. -/
theorem hindsight_gap_witness :
    ∃ (n : ℕ) (c : Fin n → ℝ) (_ : ∀ i, 0 ≤ c i) (K : Finset (Finset (Fin n))) (_ : IsCover K),
      True :=
  ⟨3, fun _ => 3 / 4, fun _ => by norm_num, allSets 3 2, isCover_allSets 3 2 (by norm_num)
    (by norm_num), trivial⟩

/-- Hypotheses of `least_dependence`: five stocks at cost `1/2` with uniform rows. The hindsight
level is `1/2` per stock and `V* = 5/2`, so the limiting gap is `0`. -/
theorem least_dependence_witness :
    ∃ (n : ℕ) (c : Fin n → ℝ) (_ : ∀ i, 0 ≤ c i) (K : Finset (Finset (Fin n))) (_ : IsCover K)
      (_ : ∑ i, hindsightLevel (c i) - optimum c K = 0), True := by
  refine ⟨5, fun _ => 1 / 2, fun _ => by norm_num, allSets 5 1,
    isCover_allSets 5 1 le_rfl (by norm_num), ?_, trivial⟩
  simp only [optimum_half, hindsightLevel_values.2.2.1]
  norm_num

/-- Inner hypotheses of `three_stock_example`: a pairwise fair law of three stocks and a trader on
one tick, and a sequence of such laws. -/
theorem three_stock_example_witness :
    (∃ (T : ℕ) (_ : 1 ≤ T) (P : PMF (Path 3 T)) (h : Path 3 T → Fin 3 → Fin T → ℝ)
      (_ : IsFair (allSets 3 2) P) (_ : IsTrader h), True) ∧
      ∃ P : ∀ T : ℕ, PMF (Path 3 T), ∀ T, IsFair (allSets 3 2) (P T) :=
  ⟨⟨1, le_rfl, _, fun _ => 0, product_pairs_fair, isTrader_zero, trivial⟩,
    fun T => uniformOn (Path 3 T), fun _ => isFair_uniformOn _⟩

end CausalTradingFairSubmarkets
