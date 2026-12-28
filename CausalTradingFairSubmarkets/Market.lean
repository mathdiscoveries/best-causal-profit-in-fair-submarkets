/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic facts on laws, expectations and profits

The costs are nonnegative in every bound on profits, values and gaps.

* `uniformOn` is the uniform law of a finite type, and `uniformOn_map_hom` says that a surjective
  homomorphism of finite groups carries it to the uniform law. Fair laws are built with it.
* `rowsUniform_of_isFair`: if the family covers all stocks, every row of a fair law is uniform.
* `deficit_nonneg` and `deficit_le`: the entropy deficit lies between `0` and `n * T`.
* `valueSet_bddAbove`, `valueSet_nonempty`: the set that defines `value` is bounded above and
  contains `0`.
* `maxProfitSet_bddAbove`: the set that defines `maxProfit` is bounded above.
* `regret_nonneg`: the gap to hindsight is nonnegative.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

open scoped ENNReal

/-! ### Uniform laws -/

/-- The uniform law of a nonempty finite type. -/
noncomputable def uniformOn (Ω : Type) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => ((Fintype.card Ω : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _))

/-- A surjective homomorphism carries the uniform law to the uniform law. This replaces the counting
of preimages in the fairness checks. -/
theorem uniformOn_map_hom {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) : (uniformOn G).map f = uniformOn H := by
  classical
  have key : ∀ y, (uniformOn G).map f y = (uniformOn G).map f 1 := by
    intro y
    obtain ⟨g, rfl⟩ := hf y
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => ?_
    have : f g = f x ↔ 1 = f (g⁻¹ * x) := by
      rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, mul_one]
    simp [uniformOn, this]
  have hsum := ((uniformOn G).map f).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl (fun y _ => key y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  ext y
  rw [key y]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- The number of histories of a set of stocks. -/
theorem card_histories (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) :
    Fintype.card (ι → Fin T → ℤˣ) = 2 ^ (Fintype.card ι * T) := by
  simp [Fintype.card_units_int, ← pow_mul, mul_comm]

/-- Fairness restated with `uniformOn`. -/
theorem isFair_iff {n T : ℕ} (K : Finset (Finset (Fin n))) (P : PMF (Path n T)) :
    IsFair K P ↔ ∀ S ∈ K,
      P.map (fun (x : Path n T) (i : S) => x i) = uniformOn (S → Fin T → ℤˣ) := by
  have h : ∀ (S : Finset (Fin n)) (y : S → Fin T → ℤˣ),
      uniformOn (S → Fin T → ℤˣ) y = (2 ^ (S.card * T))⁻¹ := by
    intro S y
    show ((Fintype.card (S → Fin T → ℤˣ) : ℕ) : ℝ≥0∞)⁻¹ = _
    rw [card_histories, Fintype.card_coe]
    push_cast
    rfl
  constructor
  · intro H S hS
    ext y
    rw [H S hS y, h]
  · intro H S hS y
    rw [H S hS, h]

/-- Row uniformity restated with `uniformOn`. -/
theorem rowsUniform_iff {n T : ℕ} (P : PMF (Path n T)) :
    RowsUniform P ↔ ∀ i : Fin n, P.map (fun x : Path n T => x i) = uniformOn (Fin T → ℤˣ) := by
  have h : ∀ y : Fin T → ℤˣ, uniformOn (Fin T → ℤˣ) y = (2 ^ T)⁻¹ := by
    intro y
    show ((Fintype.card (Fin T → ℤˣ) : ℕ) : ℝ≥0∞)⁻¹ = _
    simp [Fintype.card_units_int]
  constructor
  · intro H i
    ext y
    rw [H i y, h]
  · intro H i y
    rw [H i, h]

/-- The image of a uniform law under a homomorphism is fair when every projection to a member of the
family is onto. -/
theorem isFair_map_hom {G : Type} [Group G] [Fintype G] {n T : ℕ} (f : G →* Path n T)
    (K : Finset (Finset (Fin n)))
    (hf : ∀ S ∈ K, ∀ y : S → Fin T → ℤˣ, ∃ g : G, ∀ i : S, f g i = y i) :
    IsFair K ((uniformOn G).map f) := by
  rw [isFair_iff]
  intro S hS
  let r : Path n T →* (S → Fin T → ℤˣ) :=
    { toFun := fun x i => x i, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have h := uniformOn_map_hom (r.comp f) fun y => by
    obtain ⟨g, hg⟩ := hf S hS y
    exact ⟨g, funext hg⟩
  rw [← h, PMF.map_comp]
  rfl

/-- The law under which all ticks are independent fair coins is fair for every family. -/
theorem isFair_uniformOn {n T : ℕ} (K : Finset (Finset (Fin n))) :
    IsFair K (uniformOn (Path n T)) := by
  classical
  have h := isFair_map_hom (MonoidHom.id (Path n T)) K fun S _ y =>
    ⟨fun i => if hi : i ∈ S then y ⟨i, hi⟩ else 1, fun i => by simp⟩
  have hid : (uniformOn (Path n T)).map (MonoidHom.id (Path n T)) = uniformOn (Path n T) :=
    PMF.map_id _
  rwa [hid] at h

/-- Every single row of a fair law is uniform when the family covers all stocks. -/
theorem rowsUniform_of_isFair {n T : ℕ} {K : Finset (Finset (Fin n))} (hK : IsCover K)
    {P : PMF (Path n T)} (hP : IsFair K P) : RowsUniform P := by
  classical
  rw [rowsUniform_iff]
  intro i
  obtain ⟨S, hS, hi⟩ := hK.2 i
  let e : (S → Fin T → ℤˣ) →* (Fin T → ℤˣ) := Pi.evalMonoidHom _ ⟨i, hi⟩
  have h := uniformOn_map_hom e fun y => ⟨fun _ => y, rfl⟩
  rw [← (isFair_iff K P).1 hP S hS, PMF.map_comp] at h
  exact h

/-! ### Expectations -/

/-- The probabilities of a law add up to one. -/
theorem sum_toReal {Ω : Type} [Fintype Ω] (P : PMF Ω) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ => P.apply_ne_top x, ← tsum_fintype (L := .unconditional _),
    P.tsum_coe, ENNReal.toReal_one]

/-- The expectation of a constant. -/
theorem expect_const {n T : ℕ} (P : PMF (Path n T)) (a : ℝ) : expect P (fun _ => a) = a := by
  rw [expect, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Monotonicity of the expectation. -/
theorem expect_mono {n T : ℕ} (P : PMF (Path n T)) {f g : Path n T → ℝ} (h : ∀ x, f x ≤ g x) :
    expect P f ≤ expect P g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

/-- Expectation of a difference. -/
theorem expect_sub {n T : ℕ} (P : PMF (Path n T)) (f g : Path n T → ℝ) :
    expect P (fun x => f x - g x) = expect P f - expect P g := by
  simp [expect, mul_sub]

/-- Expectation of a finite sum. -/
theorem expect_sum {n T : ℕ} {ι : Type} (s : Finset ι) (P : PMF (Path n T))
    (f : ι → Path n T → ℝ) :
    expect P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect P (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- The expectation of a function of a finite image. -/
theorem sum_map_mul {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (P : PMF Ω) (f : Ω → Ω')
    (F : Ω' → ℝ) : ∑ y, ((P.map f) y).toReal * F y = ∑ x, (P x).toReal * F (f x) := by
  classical
  have h : ∀ y, ((P.map f) y).toReal = ∑ x, if y = f x then (P x).toReal else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    · intro x _
      split_ifs
      · exact P.apply_ne_top x
      · simp
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

/-- The expectation of a function of one uniform row. -/
theorem expect_row {n T : ℕ} {P : PMF (Path n T)} (hP : RowsUniform P) (i : Fin n)
    (F : (Fin T → ℤˣ) → ℝ) : expect P (fun x => F (x i)) = (∑ y, F y) / 2 ^ T := by
  have h := sum_map_mul P (fun x : Path n T => x i) F
  rw [expect, ← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hP i y]
  simp [div_eq_mul_inv, mul_comm]

/-! ### The entropy deficit -/

/-- The entropy is nonnegative, so the deficit is at most `n * T`. -/
theorem deficit_le {n T : ℕ} (P : PMF (Path n T)) : deficit P ≤ (n : ℝ) * T := by
  have h : 0 ≤ ∑ x, Real.negMulLog (P x).toReal := Finset.sum_nonneg fun x _ =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using P.coe_le_one x))
  have h2 := div_nonneg h (Real.log_nonneg one_le_two)
  unfold deficit
  linarith

/-- The number of paths. -/
theorem card_path (n T : ℕ) : Fintype.card (Path n T) = 2 ^ (n * T) := by
  simpa using card_histories (Fin n) T

/-- The entropy is at most `n * T` bits, so the deficit is nonnegative. -/
theorem deficit_nonneg {n T : ℕ} (P : PMF (Path n T)) : 0 ≤ deficit P := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN : (0 : ℝ) < Fintype.card (Path n T) := by exact_mod_cast Fintype.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : Path n T => (Fintype.card (Path n T) : ℝ)⁻¹) (p := fun x => (P x).toReal)
    (fun _ _ => (inv_pos.2 hN).le) (by simp)
    (fun _ _ => ENNReal.toReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum, sum_toReal, mul_one] at hJ
  have h1 : ∑ x, Real.negMulLog (P x).toReal ≤ Real.log (Fintype.card (Path n T)) := by
    have h2 := mul_le_mul_of_nonneg_left hJ hN.le
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, Real.negMulLog, Real.log_inv] at h2
    refine h2.trans (le_of_eq ?_)
    field_simp
  rw [card_path] at h1
  push_cast at h1
  rw [Real.log_pow] at h1
  push_cast at h1
  unfold deficit
  rw [sub_nonneg, div_le_iff₀ hl]
  exact h1

/-! ### Bounds on profits -/

/-- A tick has absolute value one. -/
theorem abs_tick (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- With a nonnegative cost the profit in one stock is at most the number of ticks. -/
theorem stockProfit_le {T : ℕ} {c : ℝ} (hc : 0 ≤ c) {g : Fin T → ℝ} (hg : ∀ t, |g t| ≤ 1)
    (x : Fin T → ℤˣ) : stockProfit c g x ≤ T := by
  have h1 : ∑ t, g t * ((x t : ℤ) : ℝ) ≤ ∑ _t : Fin T, (1 : ℝ) :=
    Finset.sum_le_sum fun t _ =>
      (le_abs_self _).trans (by rw [abs_mul, abs_tick, mul_one]; exact hg t)
  have h2 : 0 ≤ c * ∑ t ∈ Finset.range (T + 1), |held g (t + 1) - held g t| :=
    mul_nonneg hc (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  unfold stockProfit
  linarith

/-- With nonnegative costs the total profit is at most the number of stock-ticks. -/
theorem profit_le {n T : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {g : Fin n → Fin T → ℝ}
    (hg : IsPosition g) (x : Path n T) : profit c g x ≤ (n : ℝ) * T := by
  have h : profit c g x ≤ ∑ _i : Fin n, (T : ℝ) :=
    Finset.sum_le_sum fun i _ => stockProfit_le (hc i) (hg i) (x i)
  simpa using h

/-- The empty position earns nothing. -/
theorem stockProfit_zero {T : ℕ} (c : ℝ) (x : Fin T → ℤˣ) : stockProfit c 0 x = 0 := by
  have h : ∀ t, held (0 : Fin T → ℝ) t = 0 := fun t => by simp [held]
  simp [stockProfit, h]

/-- The empty portfolio earns nothing. -/
theorem profit_zero {n T : ℕ} (c : Fin n → ℝ) (x : Path n T) : profit c 0 x = 0 :=
  Finset.sum_eq_zero fun i _ => stockProfit_zero (c i) (x i)

/-- Staying flat is a trader. -/
theorem isTrader_zero {n T : ℕ} : IsTrader (fun (_ : Path n T) => (0 : Fin n → Fin T → ℝ)) :=
  ⟨fun _ _ _ => by simp, fun _ _ _ _ _ => rfl⟩

/-- With nonnegative costs the set whose supremum is `value c K T` is bounded above. -/
theorem valueSet_bddAbove {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (T : ℕ) :
    BddAbove {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧ v = expect P (fun x => profit c (h x) x)} := by
  refine ⟨(n : ℝ) * T, ?_⟩
  rintro _ ⟨P, h, -, hh, rfl⟩
  exact (expect_mono P fun x => profit_le hc (hh.1 x) x).trans_eq (expect_const P _)

/-- The set whose supremum is `value c K T` contains `0`. -/
theorem valueSet_nonempty {n : ℕ} (c : Fin n → ℝ) (K : Finset (Finset (Fin n))) (T : ℕ) :
    (0 : ℝ) ∈ {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧ v = expect P (fun x => profit c (h x) x)} := by
  refine ⟨uniformOn (Path n T), fun _ => 0, isFair_uniformOn K, isTrader_zero, ?_⟩
  simp only [profit_zero]
  exact (expect_const _ _).symm

/-- With nonnegative costs the expected profit under any fair law is at most the value. -/
theorem le_value {n T : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {K : Finset (Finset (Fin n))}
    {P : PMF (Path n T)} (hP : IsFair K P) {h : Path n T → Fin n → Fin T → ℝ} (hh : IsTrader h) :
    expect P (fun x => profit c (h x) x) ≤ value c K T :=
  le_csSup (valueSet_bddAbove hc K T) ⟨P, h, hP, hh, rfl⟩

/-- The set whose supremum is `maxProfit c x` is bounded above. -/
theorem maxProfitSet_bddAbove {n T : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (x : Path n T) :
    BddAbove {v : ℝ | ∃ g : Fin n → Fin T → ℝ, IsPosition g ∧ v = profit c g x} := by
  refine ⟨(n : ℝ) * T, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact profit_le hc hg x

/-- Every position path earns at most the hindsight profit. -/
theorem profit_le_maxProfit {n T : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {g : Fin n → Fin T → ℝ} (hg : IsPosition g) (x : Path n T) :
    profit c g x ≤ maxProfit c x :=
  le_csSup (maxProfitSet_bddAbove hc x) ⟨g, hg, rfl⟩

/-- The gap to hindsight is nonnegative. -/
theorem regret_nonneg {n T : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (P : PMF (Path n T))
    {h : Path n T → Fin n → Fin T → ℝ} (hh : IsTrader h) : 0 ≤ regret c P h := by
  rw [← expect_const P 0]
  exact expect_mono P fun x => sub_nonneg.2 (profit_le_maxProfit hc (hh.1 x) x)

end CausalTradingFairSubmarkets
