/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer `M_c(β)` and first facts on `ψ_c` and `W_c`

Throughout `c ≥ 0`, `β > 0` and `R ≥ 0`.

* `maxDepth_spec`: the integer exists, is at least `⌊2c⌋ + 1`, and separates the signs of `S_j`.
* `psi_zero_cost`: the case without cost.
* `psi_pos`, `curve_bddBelow`, `curve_nonneg`: the infimum that defines `W_c` is over a set bounded
  below by `0`.
* `maxDepth_half`, `psi_half`, `curve_half`: explicit values at cost `1/2`, the first two for
  `cosh β > 3/2` and the last for `4/5 ≤ R ≤ 1`.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- Growth of `sinh` that makes the set defining `maxDepth` bounded. -/
theorem sinh_quadratic_lower (y : ℝ) (hy : 0 ≤ y) : y ^ 2 / 8 ≤ Real.sinh y := by
  have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : (1 + y / 2) * (1 + y / 2) ≤ Real.exp (y / 2) * Real.exp (y / 2) :=
    mul_self_le_mul_self (by linarith) h1
  rw [Real.sinh_eq, h2]
  nlinarith

/-- Lemma 1 of the written proof, existence of the maximum: the set is bounded. -/
theorem depthSet_bddAbove (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) :
    BddAbove {M : ℕ | Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ (M : ℝ) * Real.sinh β} := by
  refine ⟨⌈4 * c + 32 * Real.sinh β / β ^ 2⌉₊, fun M hM => ?_⟩
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hq : 0 < 32 * Real.sinh β / β ^ 2 := by positivity
  suffices h : (M : ℝ) ≤ 4 * c + 32 * Real.sinh β / β ^ 2 by
    exact_mod_cast h.trans (Nat.le_ceil _)
  by_contra hcon
  push Not at hcon
  have hM4 : 4 * c < M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have h1 := sinh_quadratic_lower (β * ((M : ℝ) - 2 * c)) (by nlinarith)
  have h2 : (β * ((M : ℝ) - 2 * c)) ^ 2 / 8 ≤ M * Real.sinh β := h1.trans hM
  have h3 : ((M : ℝ) / 2) ^ 2 ≤ ((M : ℝ) - 2 * c) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : β ^ 2 * ((M : ℝ) / 2) ^ 2 ≤ β ^ 2 * ((M : ℝ) - 2 * c) ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 32 * Real.sinh β / β ^ 2 < M := by linarith
  rw [div_lt_iff₀ (by positivity)] at h5
  nlinarith

/-- Lemma 1 of the written proof, lower bound for the maximum. -/
theorem baseDepth_mem (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) :
    baseDepth c ∈ {M : ℕ | Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ (M : ℝ) * Real.sinh β} := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have h1 : (⌊2 * c⌋₊ : ℝ) ≤ 2 * c := Nat.floor_le (by linarith)
  have h0 : (0 : ℝ) ≤ (⌊2 * c⌋₊ : ℝ) := Nat.cast_nonneg _
  simp only [Set.mem_ofPred_eq, baseDepth, Nat.cast_add, Nat.cast_one]
  calc Real.sinh (β * ((⌊2 * c⌋₊ : ℝ) + 1 - 2 * c)) ≤ Real.sinh β :=
        Real.sinh_le_sinh.2 (by nlinarith)
    _ ≤ ((⌊2 * c⌋₊ : ℝ) + 1) * Real.sinh β := by nlinarith

/-- The number `m` exceeds `2c`. -/
theorem lt_baseDepth (c : ℝ) : 2 * c < baseDepth c := by
  simpa [baseDepth] using Nat.lt_floor_add_one (2 * c)

/-- For `c ≥ 0` and `β > 0` the integer `M = M_c(β)` exists: it is the largest natural number with
`sinh (β (M - 2c)) ≤ M sinh β`. Moreover `M ≥ m = ⌊2c⌋ + 1` and `S_M(β) ≤ 0 < S_{M+1}(β)`. -/
theorem maxDepth_spec (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) :
    IsGreatest {M : ℕ | Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ (M : ℝ) * Real.sinh β}
        (maxDepth c β) ∧
      baseDepth c ≤ maxDepth c β ∧
      logRatio c (maxDepth c β) β ≤ 0 ∧ 0 < logRatio c (maxDepth c β + 1) β := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hbdd := depthSet_bddAbove c β hc hβ
  have hmem := baseDepth_mem c β hc hβ
  have hG : IsGreatest {M : ℕ | Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ (M : ℝ) * Real.sinh β}
      (maxDepth c β) := ⟨Nat.sSup_mem ⟨_, hmem⟩ hbdd, fun M hM => le_csSup hbdd hM⟩
  have hle : baseDepth c ≤ maxDepth c β := hG.2 hmem
  have hlt : 2 * c < (maxDepth c β : ℝ) := (lt_baseDepth c).trans_le (by exact_mod_cast hle)
  have hM0 : (0 : ℝ) < maxDepth c β := by linarith
  refine ⟨hG, hle, ?_, ?_⟩
  · refine Real.log_nonpos ?_ ?_
    · exact div_nonneg (Real.sinh_nonneg_iff.2 (by nlinarith)) (by positivity)
    · exact (div_le_one (by positivity)).2 hG.1
  · refine Real.log_pos ((one_lt_div (by positivity)).2 ?_)
    by_contra hcon
    have := hG.2 (show maxDepth c β + 1 ∈ _ from not_lt.1 hcon)
    omega

/-- Strict superadditivity of `sinh`, used to find `M_0(β)`. -/
theorem nat_mul_sinh_lt (β : ℝ) (hβ : 0 < β) (k : ℕ) :
    ((k : ℝ) + 2) * Real.sinh β < Real.sinh (β * ((k : ℝ) + 2)) := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hc : 1 < Real.cosh β := Real.one_lt_cosh.2 hβ.ne'
  induction k with
  | zero =>
    have : β * (((0 : ℕ) : ℝ) + 2) = 2 * β := by push_cast; ring
    rw [this, Real.sinh_two_mul]
    push_cast
    nlinarith
  | succ k ih =>
    have : β * (((k + 1 : ℕ) : ℝ) + 2) = β * ((k : ℝ) + 2) + β := by push_cast; ring
    rw [this, Real.sinh_add]
    have h1 : 1 ≤ Real.cosh (β * ((k : ℝ) + 2)) := Real.one_le_cosh _
    have h2 : 0 < Real.sinh (β * ((k : ℝ) + 2)) := Real.sinh_pos_iff.2 (by positivity)
    push_cast
    nlinarith

/-- Without cost, `M_0(β) = 1` and `ψ_0(β) = log (cosh β)` for every `β > 0`. -/
theorem psi_zero_cost (β : ℝ) (hβ : 0 < β) :
    maxDepth 0 β = 1 ∧ psi 0 β = Real.log (Real.cosh β) := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hM : maxDepth 0 β = 1 := by
    obtain ⟨hG, hle, -, -⟩ := maxDepth_spec 0 β le_rfl hβ
    have h1 : baseDepth 0 = 1 := by simp [baseDepth]
    refine le_antisymm ?_ (h1 ▸ hle)
    by_contra hcon
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ maxDepth 0 β by omega)
    have h2 := hG.1
    simp only [Set.mem_ofPred_eq, hk, mul_zero, sub_zero] at h2
    have h3 := nat_mul_sinh_lt β hβ k
    push_cast at h2
    rw [add_comm (2 : ℝ)] at h2
    linarith
  refine ⟨hM, ?_⟩
  have h1 : logRatio 0 1 β = 0 := by simp [logRatio, hs.ne']
  have h2 : logRatio 0 2 β = Real.log (Real.cosh β) := by
    have : β * (((2 : ℕ) : ℝ) - 2 * 0) = 2 * β := by push_cast; ring
    rw [logRatio, this, Real.sinh_two_mul]
    congr 1
    push_cast
    field_simp
  simp [psi, hM, h1, h2]

/-- The function `ψ_c` is positive on `(0, ∞)`. -/
theorem psi_pos (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) : 0 < psi c β := by
  obtain ⟨-, hle, h1, h2⟩ := maxDepth_spec c β hc hβ
  have hM : (0 : ℝ) < maxDepth c β := by
    have : 0 < maxDepth c β := lt_of_lt_of_le (Nat.succ_pos _) hle
    exact_mod_cast this
  have h3 : logRatio c (maxDepth c β) β / ((maxDepth c β : ℝ) + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h1 (by positivity)
  have h4 := div_pos h2 hM
  unfold psi
  linarith

/-- The set whose infimum is `W_c(R)` consists of nonnegative numbers. -/
theorem curve_mem_nonneg (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    ∀ v ∈ (fun β : ℝ => (R * Real.log 2 + psi c β) / β) '' Set.Ioi 0, 0 ≤ v := by
  rintro _ ⟨β, hβ, rfl⟩
  have := psi_pos c β hc hβ
  have h2 : 0 ≤ R * Real.log 2 := mul_nonneg hR (Real.log_nonneg one_le_two)
  exact div_nonneg (by linarith) (le_of_lt hβ)

/-- The infimum that defines `W_c(R)` is over a set bounded below. -/
theorem curve_bddBelow (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    BddBelow ((fun β : ℝ => (R * Real.log 2 + psi c β) / β) '' Set.Ioi 0) :=
  ⟨0, curve_mem_nonneg c R hc hR⟩

/-- The curve is nonnegative, which is used for totals over several stocks. -/
theorem curve_nonneg (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R) : 0 ≤ curve c R :=
  le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ioi.2 one_pos)⟩ (curve_mem_nonneg c R hc hR)

/-- Growth of `sinh` at cost `1/2`, used to find `M_{1/2}(β)`. -/
theorem half_sinh_lt (β : ℝ) (hβ : 0 < β) (hcosh : 3 / 2 < Real.cosh β) (k : ℕ) :
    ((k : ℝ) + 3) * Real.sinh β < Real.sinh (β * ((k : ℝ) + 2)) := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  induction k with
  | zero =>
    have : β * (((0 : ℕ) : ℝ) + 2) = 2 * β := by push_cast; ring
    rw [this, Real.sinh_two_mul]
    push_cast
    nlinarith
  | succ k ih =>
    have : β * (((k + 1 : ℕ) : ℝ) + 2) = β * ((k : ℝ) + 2) + β := by push_cast; ring
    rw [this, Real.sinh_add]
    have h1 : 1 ≤ Real.cosh (β * ((k : ℝ) + 2)) := Real.one_le_cosh _
    have h2 : 0 < Real.sinh (β * ((k : ℝ) + 2)) := Real.sinh_pos_iff.2 (by positivity)
    push_cast
    nlinarith

/-- The base depth at cost `1/2`. -/
theorem baseDepth_half : baseDepth (1 / 2) = 2 := by
  norm_num [baseDepth]

/-- An explicit value of `M_c(β)` with positive cost. -/
theorem maxDepth_half (β : ℝ) (hβ : 0 < β) (hcosh : 3 / 2 < Real.cosh β) :
    maxDepth (1 / 2) β = 2 := by
  obtain ⟨hG, hle, -, -⟩ := maxDepth_spec (1 / 2) β (by norm_num) hβ
  refine le_antisymm ?_ (baseDepth_half ▸ hle)
  by_contra hcon
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ maxDepth (1 / 2) β by omega)
  have h2 := hG.1
  simp only [Set.mem_ofPred_eq, hk] at h2
  have h3 := half_sinh_lt β hβ hcosh k
  have h4 : β * (((3 + k : ℕ) : ℝ) - 2 * (1 / 2)) = β * ((k : ℝ) + 2) := by push_cast; ring
  rw [h4] at h2
  push_cast at h2
  rw [add_comm (3 : ℝ)] at h2
  linarith

/-- An explicit value of `ψ_c(β)` with positive cost. -/
theorem psi_half (β : ℝ) (hβ : 0 < β) (hcosh : 3 / 2 < Real.cosh β) :
    psi (1 / 2) β = Real.log (2 * Real.cosh β / 3) / 2 + Real.log 2 / 3 := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have h1 : logRatio (1 / 2) 2 β = -Real.log 2 := by
    have : β * (((2 : ℕ) : ℝ) - 2 * (1 / 2)) = β := by push_cast; ring
    rw [logRatio, this, ← Real.log_inv]
    congr 1
    push_cast
    field_simp
  have h2 : logRatio (1 / 2) 3 β = Real.log (2 * Real.cosh β / 3) := by
    have : β * (((3 : ℕ) : ℝ) - 2 * (1 / 2)) = 2 * β := by push_cast; ring
    rw [logRatio, this, Real.sinh_two_mul]
    congr 1
    push_cast
    field_simp
  rw [psi, maxDepth_half β hβ hcosh, h1, h2]
  push_cast
  ring

/-- Numerical bound on `log 3` used in `curve_half`. -/
theorem log_three_le : Real.log 3 ≤ 8 / 5 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 8) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- At cost `1/2` the curve is at most the hindsight level. -/
theorem curve_half_le (R : ℝ) (hR : R ∈ Set.Icc (0 : ℝ) 1) : curve (1 / 2) R ≤ 1 / 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β : ℝ, 2 ≤ β ∧ 2 * Real.log 2 / ε ≤ β :=
    ⟨max 2 (2 * Real.log 2 / ε), le_max_left _ _, le_max_right _ _⟩
  have hβ : 0 < β := by linarith
  have hexp : β + 1 ≤ Real.exp β := Real.add_one_le_exp β
  have hexpn : 0 < Real.exp (-β) := Real.exp_pos _
  have hcosh : 3 / 2 < Real.cosh β := by rw [Real.cosh_eq]; linarith
  have hneg : Real.exp (-β) ≤ Real.exp β := Real.exp_le_exp.2 (by linarith)
  have h1 : Real.log (2 * Real.cosh β / 3) ≤ β := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.cosh_eq]
    linarith
  refine (csInf_le (curve_bddBelow (1 / 2) R (by norm_num) hR.1)
    (Set.mem_image_of_mem _ (Set.mem_Ioi.2 hβ))).trans ?_
  have h2 : 2 * Real.log 2 ≤ β * ε := (div_le_iff₀ hε).1 hβ2
  have h3 : R * Real.log 2 ≤ Real.log 2 := by nlinarith [hR.2]
  show (R * Real.log 2 + psi (1 / 2) β) / β ≤ 1 / 2 + ε
  rw [div_le_iff₀ hβ, psi_half β hβ hcosh]
  nlinarith

/-- At cost `1/2` the curve reaches the hindsight level `1/2` at budget `4/5` at the latest. -/
theorem curve_half (R : ℝ) (hR : R ∈ Set.Icc (4 / 5 : ℝ) 1) : curve (1 / 2) R = 1 / 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_antisymm (curve_half_le R ⟨by linarith [hR.1], hR.2⟩) ?_
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ioi.2 one_pos)⟩ ?_
  rintro _ ⟨β, hβ, rfl⟩
  have hβ : 0 < β := hβ
  have h3 := log_three_le
  have hRl : 4 / 5 * Real.log 2 ≤ R * Real.log 2 := mul_le_mul_of_nonneg_right hR.1 hl.le
  show 1 / 2 ≤ (R * Real.log 2 + psi (1 / 2) β) / β
  rw [le_div_iff₀ hβ]
  rcases le_or_gt β (Real.log 3) with h | h
  · have := psi_pos (1 / 2) β (by norm_num) hβ
    linarith
  · have he : 3 < Real.exp β := (Real.log_lt_iff_lt_exp (by norm_num)).1 h
    have hcosh : Real.exp β / 2 < Real.cosh β := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-β)]
    rw [psi_half β hβ (by linarith)]
    have h4 : β - Real.log 3 ≤ Real.log (2 * Real.cosh β / 3) := by
      rw [← Real.log_exp β, ← Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith

end CausalTradingFairSubmarkets
