/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Strategy
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical tick paths

Let `c ≥ 0` and `β > 0`, and let the horizon `T` be large. The constants of the cycles add up to about `-T ψ_c(β)` for all but a small fraction of the tick
paths (`typical_gain`), by a second moment bound for a martingale with bounded increments. For
all `η, δ > 0` and all large `T`, the average of `exp (β · profit + drift)` over any finite mixture
of strategies is at most `exp (η T)` for all but a fraction `δ` of the tick paths (`typical_moment`).
Here `drift` is the sum of the constants of the cycles over the whole path.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-- The total of the constants over the whole horizon, for the first cycle started at depth `0`. -/
noncomputable def drift (c β : ℝ) {T : ℕ} (x : Fin T → ℤˣ) : ℝ :=
  gainSum c β (maxDepth c β) 0 (extend x) T

/-- The sum of the constants of the cycles after `m` ticks plus the potential `potV` at the depth
reached then, centred by adding `m * psi c β`. -/
noncomputable def centred (c β : ℝ) {T : ℕ} (m : ℕ) (x : Fin T → ℤˣ) : ℝ :=
  gainSum c β (maxDepth c β) 0 (extend x) m +
    potV c β (maxDepth c β) (stateAt (maxDepth c β) 0 (extend x) m).2 + m * psi c β

/-- A bound for the increments of `centred`. -/
noncomputable def incBound (c β : ℝ) : ℝ :=
  2 * psi c β * maxDepth c β + |psi c β + Real.log (kapU c β (maxDepth c β))|

theorem increment_eq {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (z : ℤˣ × ℤ) (u : ℤˣ) :
    gain c β (maxDepth c β) z u + potV c β (maxDepth c β) (step (maxDepth c β) z u).2 -
        potV c β (maxDepth c β) z.2 + psi c β =
      (2 * psi c β * z.2 + (psi c β + Real.log (kapU c β (maxDepth c β)))) *
        (((z.1 * u : ℤˣ) : ℤ) : ℝ) := by
  rw [gain_add_potV hc hβ rfl]
  have hs : (((z.1 * u : ℤˣ) : ℤ) : ℝ) ^ 2 = 1 := by
    rcases unit_cases (z.1 * u) with h | h <;> rw [h] <;> norm_num
  push_cast at hs ⊢
  simp only [potV]
  linear_combination (-psi c β) * hs

theorem sum_centred_sq {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) {T m : ℕ} (hm : m ≤ T) :
    ∑ x : Fin T → ℤˣ, (∏ _s : Fin T, (1 / 2 : ℝ)) * centred c β m x ^ 2 ≤
      m * incBound c β ^ 2 := by
  have hw : ∑ _a : ℤˣ, (1 / 2 : ℝ) = 1 := by simp
  obtain ⟨-, hle, -, -⟩ := maxDepth_spec c β hc hβ
  obtain ⟨hM, hM0⟩ := base_facts hle
  have hψ := (psi_pos c β hc hβ).le
  induction m with
  | zero => simp [centred, gainSum, stateAt, potV]
  | succ m ih =>
    have hmT : m < T := hm
    have hcong : ∀ (x : Fin T → ℤˣ) (b : ℤˣ), ∀ s < m,
        extend (Function.update x ⟨m, hmT⟩ b) s = extend x s := fun x b s hs => by
      have hsT : s < T := hs.trans hmT
      simp only [extend, hsT, dite_true]
      exact Function.update_of_ne (fun h => hs.ne (Fin.mk.inj h)) _ _
    have hstate : ∀ (x : Fin T → ℤˣ) (b : ℤˣ), ∀ s ≤ m,
        stateAt (maxDepth c β) 0 (extend (Function.update x ⟨m, hmT⟩ b)) s =
          stateAt (maxDepth c β) 0 (extend x) s := fun x b s hs =>
      stateAt_congr _ _ fun r hr => hcong x b r (hr.trans_le hs)
    have hcent : ∀ (x : Fin T → ℤˣ) (b : ℤˣ),
        centred c β m (Function.update x ⟨m, hmT⟩ b) = centred c β m x := fun x b => by
      unfold centred gainSum
      rw [hstate x b m le_rfl]
      congr 2
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.1 hs
      rw [hstate x b s hs'.le, hcong x b s hs']
    set z : (Fin T → ℤˣ) → ℤˣ × ℤ := fun x => stateAt (maxDepth c β) 0 (extend x) m with hz
    set l : (Fin T → ℤˣ) → ℝ := fun x =>
      2 * psi c β * (z x).2 + (psi c β + Real.log (kapU c β (maxDepth c β))) with hl
    have h1 := sum_update_avg (J := Fin T) (fun _ : ℤˣ => (1 / 2 : ℝ)) hw ⟨m, hmT⟩
      (fun x u => (centred c β m x + l x * ((((z x).1 * u : ℤˣ) : ℤ) : ℝ)) ^ 2) (fun x a b => by
        simp only [hl, hz]
        rw [hcent, hstate x b m le_rfl])
    have h2 : ∀ x : Fin T → ℤˣ, centred c β (m + 1) x =
        centred c β m x + l x * ((((z x).1 * x ⟨m, hmT⟩ : ℤˣ) : ℤ) : ℝ) := fun x => by
      have e : extend x m = x ⟨m, hmT⟩ := by simp [extend, hmT]
      have h3 := increment_eq hc hβ (z x) (x ⟨m, hmT⟩)
      simp only [hl]
      rw [← h3]
      unfold centred gainSum
      rw [Finset.sum_range_succ, stateAt, e]
      push_cast
      simp only [hz]
      ring
    simp only [h2]
    rw [h1]
    have h4 : ∀ x : Fin T → ℤˣ, ∑ u : ℤˣ,
        1 / 2 * (centred c β m x + l x * ((((z x).1 * u : ℤˣ) : ℤ) : ℝ)) ^ 2 ≤
          centred c β m x ^ 2 + incBound c β ^ 2 := fun x => by
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
      have h5 : l x ^ 2 ≤ incBound c β ^ 2 := by
        obtain ⟨g0, g1⟩ := stateAt_mem hM0 le_rfl (by exact_mod_cast hM0) (extend x) m
        have hz0 : (0 : ℝ) ≤ (z x).2 := by exact_mod_cast g0
        have hz1 : ((z x).2 : ℝ) + 1 ≤ maxDepth c β := by exact_mod_cast g1
        have h6 : |l x| ≤ incBound c β := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity)]
          unfold incBound
          have := mul_le_mul_of_nonneg_left (show ((z x).2 : ℝ) ≤ maxDepth c β by linarith)
            (show 0 ≤ 2 * psi c β by positivity)
          linarith
        calc l x ^ 2 = |l x| ^ 2 := (sq_abs _).symm
          _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [huniv, Finset.sum_pair (by decide)]
      rcases Int.units_eq_one_or (z x).1 with h | h <;> rw [h] <;> push_cast <;> nlinarith
    calc _ ≤ ∑ x : Fin T → ℤˣ, (∏ _s : Fin T, (1 / 2 : ℝ)) *
          (centred c β m x ^ 2 + incBound c β ^ 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h4 x) (by positivity)
      _ = ∑ x : Fin T → ℤˣ, (∏ _s : Fin T, (1 / 2 : ℝ)) * centred c β m x ^ 2 +
          incBound c β ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, sum_prod_weights (J := Fin T) (fun _ : ℤˣ => (1 / 2 : ℝ)) hw,
            one_mul]
      _ ≤ _ := by
          push_cast
          linarith [ih hmT.le]

/-- Chebyshev's inequality for a finite uniform average. -/
theorem card_mul_le {T : ℕ} (f : (Fin T → ℤˣ) → ℝ) (hf : ∀ x, 0 ≤ f x) {a B : ℝ}
    (h : ∑ x : Fin T → ℤˣ, (1 / 2 : ℝ) ^ T * f x ≤ B) :
    a * ((Finset.univ.filter fun x => a < f x).card : ℝ) ≤ B * 2 ^ T := by
  have h1 : ∑ x, f x ≤ B * 2 ^ T := by
    rw [← Finset.mul_sum, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at h
    exact h
  refine le_trans ?_ h1
  calc a * ((Finset.univ.filter fun x => a < f x).card : ℝ) =
        ∑ x ∈ Finset.univ.filter (fun x => a < f x), a := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => a < f x), f x :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2.le
    _ ≤ ∑ x, f x := Finset.sum_le_univ_sum_of_nonneg hf

/-- The concentration of the constants of the cycles. It replaces Lemma 2 of the written proof in
the coding step. -/
theorem typical_gain {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ((Finset.univ.filter fun x : Fin T → ℤˣ =>
      η * T < |drift c β x + T * psi c β|).card : ℝ) ≤ δ * 2 ^ T := by
  obtain ⟨-, hle, -, -⟩ := maxDepth_spec c β hc hβ
  obtain ⟨hM, hM0⟩ := base_facts hle
  obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ d : ℤ, 0 ≤ d → d + 1 ≤ maxDepth c β →
      |potV c β (maxDepth c β) (d : ℝ)| ≤ V := by
    refine ⟨∑ e ∈ Finset.range (maxDepth c β), |potV c β (maxDepth c β) (e : ℝ)|,
      fun d h0 h1 => ?_⟩
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := Finset.single_le_sum (f := fun e : ℕ => |potV c β (maxDepth c β) (e : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (show e < maxDepth c β by exact_mod_cast h1))
    simpa using this
  have hB := sq_nonneg (incBound c β)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * V / η⌉₊,
    eventually_ge_atTop ⌈4 * incBound c β ^ 2 / (η ^ 2 * δ)⌉₊] with T hT hT1 hT2
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : V ≤ η * T / 2 := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hT1)
    rw [div_le_iff₀ hη] at this
    linarith
  have h2 : 4 * incBound c β ^ 2 ≤ T * (η ^ 2 * δ) := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hT2)
    rwa [div_le_iff₀ (by positivity)] at this
  have h3 := sum_centred_sq hc hβ (le_refl T)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  have h4 := card_mul_le (a := (η * T / 2) ^ 2) (fun x => centred c β T x ^ 2)
    (fun x => sq_nonneg _) h3
  have hsub : (Finset.univ.filter fun x : Fin T → ℤˣ => η * T < |drift c β x + T * psi c β|) ⊆
      Finset.univ.filter fun x : Fin T → ℤˣ => (η * T / 2) ^ 2 < centred c β T x ^ 2 := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    obtain ⟨g0, g1⟩ := stateAt_mem hM0 le_rfl (by exact_mod_cast hM0) (extend x) T
    have h5 := hV _ g0 g1
    have e : drift c β x + T * psi c β = centred c β T x -
        potV c β (maxDepth c β) (stateAt (maxDepth c β) 0 (extend x) T).2 := by
      unfold drift centred; ring
    have h6 := hx.2
    rw [e] at h6
    have h7 := abs_sub (centred c β T x)
      (potV c β (maxDepth c β) (stateAt (maxDepth c β) 0 (extend x) T).2)
    rw [← sq_abs (centred c β T x)]
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h5 : ((Finset.univ.filter fun x : Fin T → ℤˣ =>
      η * T < |drift c β x + T * psi c β|).card : ℝ) ≤
        ((Finset.univ.filter fun x : Fin T → ℤˣ =>
          (η * T / 2) ^ 2 < centred c β T x ^ 2).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine h5.trans (le_of_mul_le_mul_left (h4.trans ?_) (show 0 < (η * T / 2) ^ 2 by positivity))
  have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (T : ℝ) * 2 ^ T / 4 by positivity)
  linarith

/-- Markov's inequality for the exponential moment of a finite mixture. -/
theorem typical_moment {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∀ {I : Type} [Fintype I] (m : I → ℝ)
      (g : I → (Fin T → ℤˣ) → Fin T → ℝ), (∀ w, 0 ≤ m w) → ∑ w, m w = 1 →
        (∀ w, IsStrategy (g w)) → ((Finset.univ.filter fun x : Fin T → ℤˣ =>
          Real.exp (η * T) < ∑ w, m w * Real.exp (β * stockProfit c (g w x) x +
            drift c β x)).card : ℝ) ≤ δ * 2 ^ T := by
  have h1 : Tendsto (fun T : ℕ => Real.exp (η * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη)
  filter_upwards [h1.eventually_ge_atTop (Real.exp (2 * potBound c β (maxDepth c β)) / δ)]
    with T hT I _ m g hm0 hm1 hg
  rw [div_le_iff₀ hδ] at hT
  have h2 : ∑ x : Fin T → ℤˣ, (1 / 2 : ℝ) ^ T * ∑ w, m w * Real.exp (β * stockProfit c (g w x) x +
      drift c β x) ≤ Real.exp (2 * potBound c β (maxDepth c β)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ w, m w * ∑ x : Fin T → ℤˣ, (1 / 2 : ℝ) ^ T *
          Real.exp (β * stockProfit c (g w x) x + drift c β x) :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ w, m w * Real.exp (2 * potBound c β (maxDepth c β)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (strategy_upper hc hβ (hg w)) (hm0 w)
      _ = _ := by rw [← Finset.sum_mul, hm1, one_mul]
  have h3 := card_mul_le (a := Real.exp (η * T)) _
    (fun x => Finset.sum_nonneg fun w _ => mul_nonneg (hm0 w) (Real.exp_pos _).le) h2
  refine le_of_mul_le_mul_left (h3.trans ?_) (Real.exp_pos (η * T))
  have := mul_le_mul_of_nonneg_right hT (show 0 ≤ (2 : ℝ) ^ T by positivity)
  linarith

end CausalTradingFairSubmarkets
