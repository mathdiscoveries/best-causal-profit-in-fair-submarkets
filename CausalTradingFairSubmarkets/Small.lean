/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import CausalTradingFairSubmarkets.Breakpoints
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The function `ψ_c` near zero

For every fixed `c ≥ 0`, `ψ_c(β) = β ^ 2 / 2 + O(β ^ (8 / 3))` as `β → 0+`. To keep the exponents
integral the bound is stated at `β = t ^ 3` (`psi_small`): the error is at most `K * t ^ 8` for
`0 < t ≤ t₀`. This is Lemma 7 of the written proof.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-! ### Elementary bounds on `[0, 1]` -/

/-- Taylor bound for `sinh`. -/
theorem abs_sinh_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |Real.sinh y - (y + y ^ 3 / 6)| ≤ y ^ 5 / 100 := by
  have b1 := Real.exp_bound (x := y) (by rwa [abs_of_nonneg h0]) (n := 5) (by norm_num)
  have b2 := Real.exp_bound (x := -y) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 5) (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_nonneg h0, abs_le] at b1 b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b1 b2
  norm_num [Nat.factorial] at b1 b2
  rw [abs_le, Real.sinh_eq]
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

/-- Taylor bound for `cosh`. -/
theorem abs_cosh_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |Real.cosh y - (1 + y ^ 2 / 2)| ≤ y ^ 4 / 18 := by
  have b1 := Real.exp_bound (x := y) (by rwa [abs_of_nonneg h0]) (n := 4) (by norm_num)
  have b2 := Real.exp_bound (x := -y) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 4) (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_nonneg h0, abs_le] at b1 b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b1 b2
  norm_num [Nat.factorial] at b1 b2
  have hp : 0 ≤ y ^ 4 := by positivity
  rw [abs_le, Real.cosh_eq]
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

/-- Lower bound for `sinh` on `[0, 1]`. -/
theorem sinh_lower {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y + y ^ 3 / 7 ≤ Real.sinh y := by
  have h := (abs_le.1 (abs_sinh_sub_le h0 h1)).1
  have : y ^ 5 ≤ y ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h3 : 0 ≤ y ^ 3 := by positivity
  linarith

/-- Upper bound for `sinh` on `[0, 1]`. -/
theorem sinh_upper {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.sinh y ≤ y + y ^ 3 / 5 := by
  have h := (abs_le.1 (abs_sinh_sub_le h0 h1)).2
  have : y ^ 5 ≤ y ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h3 : 0 ≤ y ^ 3 := by positivity
  linarith

/-- The function `G` of Lemma 7 of the written proof, up to fourth order. -/
theorem abs_log_sinh_div {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    |Real.log (Real.sinh y / y) - y ^ 2 / 6| ≤ y ^ 4 / 20 := by
  have h := abs_le.1 (abs_sinh_sub_le h0.le h1)
  set z : ℝ := Real.sinh y / y - 1 with hz
  have e : Real.sinh y = y * (1 + z) := by rw [hz]; field_simp; ring
  have z1 : y ^ 2 / 6 - y ^ 4 / 100 ≤ z := by
    have := h.1
    rw [e] at this
    by_contra hcon
    push Not at hcon
    nlinarith
  have z2 : z ≤ y ^ 2 / 6 + y ^ 4 / 100 := by
    have := h.2
    rw [e] at this
    by_contra hcon
    push Not at hcon
    nlinarith
  have hy4 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have hy2 : 0 < y ^ 2 := by positivity
  have z0 : 0 ≤ z := by linarith
  have e2 : Real.sinh y / y = 1 + z := by rw [hz]; ring
  rw [e2, abs_le]
  have l1 := Real.le_log_one_add_of_nonneg z0
  have l2 := Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)
  have l3 : z - z ^ 2 / 2 ≤ 2 * z / (z + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg z0 3]
  have z3 : z ^ 2 ≤ (y ^ 2 / 5) ^ 2 := pow_le_pow_left₀ z0 (by linarith) 2
  have e4 : (y ^ 2 / 5) ^ 2 = y ^ 4 / 25 := by ring
  constructor
  · linarith
  · have : 0 ≤ y ^ 4 := by positivity
    linarith

/-- The function `y coth y`, up to fourth order. -/
theorem abs_mul_coth {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    |y * Real.cosh y / Real.sinh y - 1 - y ^ 2 / 3| ≤ y ^ 4 / 5 := by
  have hs := abs_le.1 (abs_sinh_sub_le h0.le h1)
  have hc := abs_le.1 (abs_cosh_sub_le h0.le h1)
  have hsp : 0 < Real.sinh y := Real.sinh_pos_iff.2 h0
  have hsy : y ≤ Real.sinh y := Real.self_le_sinh_iff.2 h0.le
  have e : y * Real.cosh y / Real.sinh y - 1 - y ^ 2 / 3 =
      (y * Real.cosh y - Real.sinh y - y ^ 2 / 3 * Real.sinh y) / Real.sinh y := by
    field_simp
  have y5 : 0 < y ^ 5 := by positivity
  have y7 : y ^ 7 ≤ y ^ 5 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have k1 : y * Real.cosh y ≤ y * (1 + y ^ 2 / 2 + y ^ 4 / 18) :=
    mul_le_mul_of_nonneg_left (by linarith [hc.2]) h0.le
  have k2 : y * (1 + y ^ 2 / 2 - y ^ 4 / 18) ≤ y * Real.cosh y :=
    mul_le_mul_of_nonneg_left (by linarith [hc.1]) h0.le
  have k3 : y ^ 2 / 3 * Real.sinh y ≤ y ^ 2 / 3 * (y + y ^ 3 / 6 + y ^ 5 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
  have k4 : y ^ 2 / 3 * (y + y ^ 3 / 6 - y ^ 5 / 100) ≤ y ^ 2 / 3 * Real.sinh y :=
    mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
  have k5 : y ^ 4 / 5 * y ≤ y ^ 4 / 5 * Real.sinh y :=
    mul_le_mul_of_nonneg_left hsy (by positivity)
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ hsp]
    nlinarith [hs.2]
  · rw [div_le_iff₀ hsp]
    nlinarith [hs.1]

/-! ### The size of `M_c(β)` -/

/-- The integer `M_c(t ^ 3)` has exact order `t ^ (-2)`. -/
theorem maxDepth_size {c : ℝ} (hc : 0 < c) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      A ≤ maxDepth c (t ^ 3) * t ^ 2 ∧ (maxDepth c (t ^ 3) : ℝ) * t ^ 2 ≤ B := by
  set k : ℝ := min 1 c with hk
  have hk0 : 0 < k := lt_min one_pos hc
  have hk1 : k ≤ 1 := min_le_left _ _
  have hkc : k ≤ c := min_le_right _ _
  refine ⟨k / 2, 200 * c + 1 + (4 * c + 5), min 1 (k / 2), by positivity, by positivity,
    lt_min one_pos (by positivity), min_le_left _ _, fun t ht htt => ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  have htk : t ≤ k / 2 := htt.trans (min_le_right _ _)
  have hβ : 0 < t ^ 3 := by positivity
  have hβ1 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hG := (maxDepth_spec c (t ^ 3) hc.le hβ).1
  have hsβ : t ^ 3 ≤ Real.sinh (t ^ 3) := Real.self_le_sinh_iff.2 hβ.le
  constructor
  · set j : ℕ := ⌊k / t ^ 2⌋₊ with hj
    have hj1 : (j : ℝ) ≤ k / t ^ 2 := Nat.floor_le (by positivity)
    have hj2 : k / t ^ 2 < j + 1 := Nat.lt_floor_add_one _
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj3 : (j : ℝ) * t ^ 2 ≤ k := (le_div_iff₀ (by positivity)).1 hj1
    have hmem : j ∈ {M : ℕ | Real.sinh (t ^ 3 * ((M : ℝ) - 2 * c)) ≤
        (M : ℝ) * Real.sinh (t ^ 3)} := by
      show Real.sinh (t ^ 3 * ((j : ℝ) - 2 * c)) ≤ (j : ℝ) * Real.sinh (t ^ 3)
      rcases le_or_gt (j : ℝ) (2 * c) with h | h
      · calc Real.sinh (t ^ 3 * ((j : ℝ) - 2 * c)) ≤ 0 :=
              Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith))
          _ ≤ _ := by positivity
      · set y : ℝ := t ^ 3 * ((j : ℝ) - 2 * c) with hy
        have hy0 : 0 ≤ y := mul_nonneg hβ.le (by linarith)
        have hyj : y ≤ t ^ 3 * j := mul_le_mul_of_nonneg_left (by linarith) hβ.le
        have hjt : t ^ 3 * j ≤ t * k := by nlinarith
        have hy1 : y ≤ 1 := by nlinarith
        have h1 := sinh_upper hy0 hy1
        have h2 : y ^ 3 ≤ (t ^ 3 * j) ^ 3 := pow_le_pow_left₀ hy0 hyj 3
        have h3 : (t ^ 3 * (j : ℝ)) ^ 3 = t ^ 3 * ((j : ℝ) * t ^ 2) ^ 3 := by ring
        have h4 : ((j : ℝ) * t ^ 2) ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ (by positivity) hj3 3
        have h5 : k ^ 3 ≤ c := by nlinarith [mul_nonneg hk0.le hk0.le, pow_le_one₀ (n := 2) hk0.le hk1]
        have h6 : t ^ 3 * ((j : ℝ) * t ^ 2) ^ 3 ≤ t ^ 3 * c :=
          mul_le_mul_of_nonneg_left (h4.trans h5) hβ.le
        have h7 : t ^ 3 * (j : ℝ) ≤ (j : ℝ) * Real.sinh (t ^ 3) := by nlinarith
        have h8 : 0 < t ^ 3 * c := by positivity
        have h9 : y = t ^ 3 * j - 2 * (t ^ 3 * c) := by rw [hy]; ring
        rw [h3] at h2
        linarith
    have hjM : (j : ℝ) ≤ maxDepth c (t ^ 3) := by exact_mod_cast hG.2 hmem
    rw [div_lt_iff₀ (by positivity)] at hj2
    nlinarith
  · have hM := hG.1
    simp only [Set.mem_ofPred_eq] at hM
    set M : ℝ := (maxDepth c (t ^ 3) : ℝ) with hMdef
    have hM0 : 0 ≤ M := Nat.cast_nonneg _
    rcases le_or_gt M (4 * c + 5) with h | h
    · have : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
      nlinarith
    · have hu : M / 2 ≤ M - 2 * c := by linarith
      have hsl : ∀ y : ℝ, 0 ≤ y → y + y ^ 3 / 6 ≤ Real.sinh y := by
        intro y hy
        have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y - y ^ 3 / 6) (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
          intro z hz
          rw [interior_Ici] at hz
          have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y - y ^ 3 / 6)
              (Real.cosh z - 1 - (3 : ℕ) * z ^ (3 - 1) / 6) z :=
            ((Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)).sub ((hasDerivAt_pow 3 z).div_const 6)
          rw [hd.deriv]
          have hh : z / 2 ≤ Real.sinh (z / 2) :=
            Real.self_le_sinh_iff.2 (by have : 0 < z := hz; linarith)
          have hh2 : (z / 2) ^ 2 ≤ Real.sinh (z / 2) ^ 2 :=
            pow_le_pow_left₀ (by have : 0 < z := hz; linarith) hh 2
          have : 1 + z ^ 2 / 2 ≤ Real.cosh z := by
            have e : z = 2 * (z / 2) := by ring
            rw [e, Real.cosh_two_mul, Real.cosh_sq]
            nlinarith
          norm_num
          linarith
        have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
        simp at this
        linarith
      have h1 := hsl (t ^ 3 * (M - 2 * c)) (mul_nonneg hβ.le (by linarith))
      have h2 := sinh_upper hβ.le hβ1
      have h3 : M * Real.sinh (t ^ 3) ≤ M * (t ^ 3 + (t ^ 3) ^ 3 / 5) :=
        mul_le_mul_of_nonneg_left h2 hM0
      have h4 : (M / 2) ^ 3 ≤ (M - 2 * c) ^ 3 := pow_le_pow_left₀ (by positivity) hu 3
      -- divide by t ^ 3
      have h5 : t ^ 6 * (M ^ 3 / 48 - M / 5) ≤ 2 * c := by
        have h6 : t ^ 3 * (t ^ 6 * (M ^ 3 / 48 - M / 5)) ≤ t ^ 3 * (2 * c) := by
          have h7 : (t ^ 3) ^ 3 * (M / 2) ^ 3 ≤ (t ^ 3) ^ 3 * (M - 2 * c) ^ 3 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          nlinarith [h1, h3, hM, h7]
        exact le_of_mul_le_mul_left h6 hβ
      have h8 : M ^ 3 / 96 ≤ M ^ 3 / 48 - M / 5 := by
        have : 25 ≤ M ^ 2 := by nlinarith
        nlinarith
      have h9 : (M * t ^ 2) ^ 3 ≤ 192 * c := by
        have : t ^ 6 * (M ^ 3 / 96) ≤ t ^ 6 * (M ^ 3 / 48 - M / 5) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
        nlinarith
      set s : ℝ := M * t ^ 2 with hs
      have hs0 : 0 ≤ s := by positivity
      rcases le_or_gt s 1 with h10 | h10
      · linarith
      · have : s ≤ s ^ 3 := by nlinarith [mul_pos (show 0 < s by linarith) (show 0 < s - 1 by linarith)]
        linarith

/-! ### The expansion -/

/-- The mean value step in Lemma 7 of the written proof. -/
theorem psi_mul_eq {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β) :
    ∃ x ∈ Set.Ioo (j : ℝ) (j + 1),
      ((j : ℝ) + 1) * logRatio c (j + 1) β - (j : ℝ) * logRatio c j β =
        Real.log (Real.sinh (β * (x - 2 * c)) / (x * Real.sinh β)) +
          x * (β * Real.cosh (β * (x - 2 * c)) / Real.sinh (β * (x - 2 * c))) - 1 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hd : ∀ x ∈ Set.Icc (j : ℝ) (j + 1),
      HasDerivAt (fun x : ℝ => x * Real.log (Real.sinh (β * (x - 2 * c)) / (x * Real.sinh β)))
        (Real.log (Real.sinh (β * (x - 2 * c)) / (x * Real.sinh β)) +
          x * (β * Real.cosh (β * (x - 2 * c)) / Real.sinh (β * (x - 2 * c))) - 1) x := by
    intro x hx
    have hx0 : 0 < x := hj'.trans_le hx.1
    have hu : 0 < β * (x - 2 * c) := mul_pos hβ (by linarith [hx.1])
    have hsu : 0 < Real.sinh (β * (x - 2 * c)) := Real.sinh_pos_iff.2 hu
    have d1 : HasDerivAt (fun x : ℝ => Real.sinh (β * (x - 2 * c)))
        (Real.cosh (β * (x - 2 * c)) * (β * 1)) x :=
      (((hasDerivAt_id x).sub_const _).const_mul β).sinh
    have d2 : HasDerivAt (fun x : ℝ => x * Real.sinh β) (1 * Real.sinh β) x :=
      (hasDerivAt_id x).mul_const _
    have d3 := (d1.div d2 (mul_pos hx0 hs).ne').log (div_pos hsu (mul_pos hx0 hs)).ne'
    have d4 := (hasDerivAt_id x).mul d3
    refine d4.congr_deriv ?_
    simp only [Pi.div_apply, id_eq]
    generalize Real.sinh (β * (x - 2 * c)) = A at *
    generalize Real.cosh (β * (x - 2 * c)) = B at *
    field_simp
    ring
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope _ _ (show (j : ℝ) < j + 1 by linarith)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  refine ⟨x, hx, ?_⟩
  rw [he]
  simp only [logRatio]
  push_cast
  ring

/-- The numerator in Lemma 7 of the written proof, bounded in terms of `M`. -/
theorem numerator_bound {c β M x : ℝ} (hc : 0 < c) (hβ : 0 < β) (hβ1 : β ≤ 1) (hM1 : 1 ≤ M)
    (hM4 : 4 * c ≤ M) (hxM : M < x) (hxM1 : x < M + 1) (hy1 : β * (x - 2 * c) ≤ 1) :
    |Real.log (Real.sinh (β * (x - 2 * c)) / (x * Real.sinh β)) +
        x * (β * Real.cosh (β * (x - 2 * c)) / Real.sinh (β * (x - 2 * c))) - 1 -
        β ^ 2 * (M * (M + 1) / 2)| ≤
      8 * c ^ 2 / M ^ 2 + 16 * (β ^ 4 * M ^ 4) + (12 * c ^ 2 + 12 * c + 12) * (β ^ 2 * M) := by
  have hM0 : 0 < M := by linarith
  set u : ℝ := x - 2 * c with hu
  have huM : M / 2 ≤ u := by rw [hu]; linarith
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < x := by linarith
  have hxu : x ≤ 4 * u := by linarith
  have hu2 : u ≤ 2 * M := by rw [hu]; linarith
  set y : ℝ := β * u with hy
  have hy0 : 0 < y := by positivity
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy0
  have hsβ : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hlog : Real.log (Real.sinh y / (x * Real.sinh β)) =
      Real.log (Real.sinh y / y) + Real.log (u / x) - Real.log (Real.sinh β / β) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_div (by positivity)
      (by positivity)]
    congr 1
    rw [hy]
    field_simp
  have hcoth : x * (β * Real.cosh y / Real.sinh y) =
      x / u * (y * Real.cosh y / Real.sinh y) := by
    rw [hy]; field_simp
  rw [hlog, hcoth]
  have g1 := abs_le.1 (abs_log_sinh_div hy0 hy1)
  have g2 := abs_le.1 (abs_log_sinh_div hβ hβ1)
  have g3 := abs_le.1 (abs_mul_coth hy0 hy1)
  have l1 : 0 ≤ Real.log (u / x) + x / u - 1 := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < u / x by positivity)
    rw [inv_div] at this
    linarith
  have l2 : Real.log (u / x) + x / u - 1 ≤ 8 * c ^ 2 / M ^ 2 := by
    have h4 := Real.log_le_sub_one_of_pos (show 0 < u / x by positivity)
    have h5 : u / x - 1 + x / u - 1 = 4 * c ^ 2 / (u * x) := by
      have : x = u + 2 * c := by rw [hu]; ring
      field_simp
      rw [this]; ring
    have h6 : 4 * c ^ 2 / (u * x) ≤ 4 * c ^ 2 / (M / 2 * M) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul huM hxM.le hM0.le hu0.le)
    have h7 : 4 * c ^ 2 / (M / 2 * M) = 8 * c ^ 2 / M ^ 2 := by field_simp; ring
    linarith
  have hr0 : 0 < x / u := by positivity
  have hr4 : x / u ≤ 4 := (div_le_iff₀ hu0).2 hxu
  have y4 : y ^ 4 ≤ 16 * (β ^ 4 * M ^ 4) := by
    have : y ≤ β * (2 * M) := mul_le_mul_of_nonneg_left hu2 hβ.le
    have h4 := pow_le_pow_left₀ hy0.le this 4
    calc y ^ 4 ≤ _ := h4
      _ = _ := by ring
  have y40 : 0 ≤ y ^ 4 := by positivity
  have m3 : x / u * (y ^ 2 / 3) = β ^ 2 * (x * u / 3) := by rw [hy]; field_simp
  have m4 : y ^ 2 / 6 = β ^ 2 * (u ^ 2 / 6) := by rw [hy]; ring
  have hβ2 : 0 < β ^ 2 := by positivity
  have hβ4 : β ^ 4 ≤ β ^ 2 := pow_le_pow_of_le_one hβ.le hβ1 (by norm_num)
  have n1 : u ^ 2 / 6 + x * u / 3 ≤ M * (M + 1) / 2 + M := by
    have : u ≤ x := by rw [hu]; linarith
    have a1 : u ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ hu0.le (by linarith) 2
    have a2 : x * u ≤ (M + 1) * (M + 1) := mul_le_mul hxM1.le (by linarith) hu0.le (by linarith)
    nlinarith
  have n2 : M * (M + 1) / 2 - (4 * c + 1) * M ≤ u ^ 2 / 6 + x * u / 3 := by
    have h4 : (M - 2 * c) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by rw [hu]; linarith) 2
    have h5 : M * (M - 2 * c) ≤ x * u := mul_le_mul hxM.le (by rw [hu]; linarith)
      (by linarith) hx0.le
    nlinarith [mul_nonneg hc.le hM0.le, sq_nonneg c]
  have h4 := mul_le_mul_of_nonneg_left n1 hβ2.le
  have h4' := mul_le_mul_of_nonneg_left n2 hβ2.le
  have h5 : β ^ 2 ≤ β ^ 2 * M := le_mul_of_one_le_right hβ2.le hM1
  have h8 : 0 ≤ β ^ 2 * M * c ^ 2 := by positivity
  have h9 : 0 ≤ β ^ 2 * M * c := by positivity
  have h7 : 0 ≤ 8 * c ^ 2 / M ^ 2 := by positivity
  generalize Real.log (Real.sinh y / y) = P at *
  generalize Real.log (Real.sinh β / β) = Q at *
  generalize Real.log (u / x) = L at *
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = y * Real.cosh y / Real.sinh y - 1 := ⟨_, rfl⟩
  have hZ' : y * Real.cosh y / Real.sinh y = Z + 1 := by rw [hZ]; ring
  rw [← hZ] at g3
  rw [hZ']
  have m1 : x / u * Z ≤ x / u * (y ^ 2 / 3) + 4 * (y ^ 4 / 5) := by
    have a1 : x / u * Z ≤ x / u * (y ^ 2 / 3 + y ^ 4 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith [g3.2]) hr0.le
    have a2 : x / u * (y ^ 4 / 5) ≤ 4 * (y ^ 4 / 5) :=
      mul_le_mul_of_nonneg_right hr4 (by positivity)
    rw [mul_add] at a1
    linarith
  have m2 : x / u * (y ^ 2 / 3) - 4 * (y ^ 4 / 5) ≤ x / u * Z := by
    have a1 : x / u * (y ^ 2 / 3 - y ^ 4 / 5) ≤ x / u * Z :=
      mul_le_mul_of_nonneg_left (by linarith [g3.1]) hr0.le
    have a2 : x / u * (y ^ 4 / 5) ≤ 4 * (y ^ 4 / 5) :=
      mul_le_mul_of_nonneg_right hr4 (by positivity)
    rw [mul_sub] at a1
    linarith
  rw [m3] at m1 m2
  rw [m4] at g1
  obtain ⟨g11, g12⟩ := g1
  obtain ⟨g21, g22⟩ := g2
  rw [show x / u * (Z + 1) = x / u * Z + x / u by ring]
  generalize x / u * Z = W at *
  generalize x / u = X at *
  generalize 8 * c ^ 2 / M ^ 2 = V at *
  rw [abs_le]
  constructor <;> linarith

/-- Lemma 7 of the written proof in the case of a positive cost. -/
theorem psi_small_of_pos {c : ℝ} (hc : 0 < c) :
    ∃ K t₀ : ℝ, 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |psi c (t ^ 3) - (t ^ 3) ^ 2 / 2| ≤ K * t ^ 8 := by
  obtain ⟨A, B, t₁, hA, hB, ht₁, ht₁1, hsize⟩ := maxDepth_size hc
  set t₂ : ℝ := min t₁ (min (A / (4 * c + 1)) (1 / (2 * B + 1))) with ht₂
  have ht₂0 : 0 < t₂ := by positivity
  refine ⟨8 * c ^ 2 / A ^ 4 + 16 * B ^ 2 + (12 * c ^ 2 + 12 * c + 12) / A, t₂, by positivity,
    ht₂0, (min_le_left _ _).trans ht₁1, fun t ht htt => ?_⟩
  have h1 : t ≤ t₁ := htt.trans (min_le_left _ _)
  have h2 : t * (4 * c + 1) ≤ A := by
    have := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have h3 : t * (2 * B + 1) ≤ 1 := by
    have := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have ht1 : t ≤ 1 := h1.trans ht₁1
  obtain ⟨hs1, hs2⟩ := hsize t ht h1
  have hβ : 0 < t ^ 3 := by positivity
  have hβ1 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
  obtain ⟨-, hle, -, -⟩ := maxDepth_spec c (t ^ 3) hc.le hβ
  have hjc : 2 * c < maxDepth c (t ^ 3) := (lt_baseDepth c).trans_le (by exact_mod_cast hle)
  have hj0 : 0 < maxDepth c (t ^ 3) := (baseDepth_pos c).trans_le hle
  obtain ⟨x, hx, he⟩ := psi_mul_eq hjc hj0 hβ
  have hpsi : psi c (t ^ 3) = (((maxDepth c (t ^ 3) : ℝ) + 1) * logRatio c (maxDepth c (t ^ 3) + 1)
      (t ^ 3) - (maxDepth c (t ^ 3) : ℝ) * logRatio c (maxDepth c (t ^ 3)) (t ^ 3)) /
        ((maxDepth c (t ^ 3) : ℝ) * ((maxDepth c (t ^ 3) : ℝ) + 1)) := by
    have : (0 : ℝ) < maxDepth c (t ^ 3) := by exact_mod_cast hj0
    rw [psi]
    field_simp
  rw [he] at hpsi
  have hM1 : (1 : ℝ) ≤ maxDepth c (t ^ 3) := by exact_mod_cast hj0
  rw [hpsi]
  clear hpsi he hle hsize
  generalize (maxDepth c (t ^ 3) : ℝ) = M at *
  have hM0 : 0 < M := by linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have ht2t : t ^ 2 ≤ t := by nlinarith
  have hM4 : 4 * c ≤ M := by
    have a1 : t ^ 2 * (4 * c) ≤ t * (4 * c) := mul_le_mul_of_nonneg_right ht2t (by positivity)
    have : t ^ 2 * (4 * c) ≤ t ^ 2 * M := by linarith
    exact le_of_mul_le_mul_left this ht2
  have hy1 : t ^ 3 * (x - 2 * c) ≤ 1 := by
    have a1 : t ^ 3 * (x - 2 * c) ≤ t ^ 3 * (2 * M) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) hβ.le
    have a2 : t ^ 3 * (2 * M) = t * (2 * (M * t ^ 2)) := by ring
    have a3 : t * (2 * (M * t ^ 2)) ≤ t * (2 * B) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    linarith
  have E3 := numerator_bound hc hβ hβ1 hM1 hM4 hx.1 hx.2 hy1
  generalize Real.log (Real.sinh (t ^ 3 * (x - 2 * c)) / (x * Real.sinh (t ^ 3))) +
    x * (t ^ 3 * Real.cosh (t ^ 3 * (x - 2 * c)) / Real.sinh (t ^ 3 * (x - 2 * c))) - 1 = D at *
  have hMM : 0 < M * (M + 1) := by positivity
  have e1 : D / (M * (M + 1)) - (t ^ 3) ^ 2 / 2 =
      (D - (t ^ 3) ^ 2 * (M * (M + 1) / 2)) / (M * (M + 1)) := by field_simp
  rw [e1, abs_div, abs_of_pos hMM, div_le_iff₀ hMM]
  refine E3.trans ?_
  have T1 : 8 * c ^ 2 / M ^ 2 ≤ 8 * c ^ 2 / A ^ 4 * t ^ 8 * M ^ 2 := by
    have h4 : A ^ 4 ≤ (M * t ^ 2) ^ 4 := pow_le_pow_left₀ hA.le hs1 4
    rw [div_le_iff₀ (by positivity)]
    have : 8 * c ^ 2 / A ^ 4 * t ^ 8 * M ^ 2 * M ^ 2 = 8 * c ^ 2 * ((M * t ^ 2) ^ 4 / A ^ 4) := by
      ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 h4)
  have T2 : 16 * ((t ^ 3) ^ 4 * M ^ 4) ≤ 16 * B ^ 2 * t ^ 8 * M ^ 2 := by
    have h4 : (M * t ^ 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hs2 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 16 * t ^ 8 * M ^ 2 by positivity)
    calc 16 * ((t ^ 3) ^ 4 * M ^ 4) = 16 * t ^ 8 * M ^ 2 * (M * t ^ 2) ^ 2 := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have T3 : (12 * c ^ 2 + 12 * c + 12) * ((t ^ 3) ^ 2 * M) ≤
      (12 * c ^ 2 + 12 * c + 12) / A * t ^ 8 * M ^ 2 := by
    have : (12 * c ^ 2 + 12 * c + 12) / A * t ^ 8 * M ^ 2 =
        (12 * c ^ 2 + 12 * c + 12) * ((t ^ 3) ^ 2 * M) * (M * t ^ 2 / A) := by ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hA).2 hs1)
  have hK : 0 ≤ (8 * c ^ 2 / A ^ 4 + 16 * B ^ 2 + (12 * c ^ 2 + 12 * c + 12) / A) * t ^ 8 := by
    positivity
  have hfin := mul_le_mul_of_nonneg_left (show M ^ 2 ≤ M * (M + 1) by nlinarith) hK
  refine le_trans ?_ hfin
  calc _ ≤ 8 * c ^ 2 / A ^ 4 * t ^ 8 * M ^ 2 + 16 * B ^ 2 * t ^ 8 * M ^ 2 +
        (12 * c ^ 2 + 12 * c + 12) / A * t ^ 8 * M ^ 2 := add_le_add (add_le_add T1 T2) T3
    _ = _ := by ring

/-- Lemma 7 of the written proof: `ψ_c(β) = β ^ 2 / 2 + O(β ^ (8 / 3))` as `β → 0+`, stated at
`β = t ^ 3`. -/
theorem psi_small {c : ℝ} (hc : 0 ≤ c) :
    ∃ K t₀ : ℝ, 0 < K ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |psi c (t ^ 3) - (t ^ 3) ^ 2 / 2| ≤ K * t ^ 8 := by
  rcases hc.eq_or_lt with rfl | hc
  · refine ⟨1, 1, one_pos, one_pos, le_rfl, fun t ht ht1 => ?_⟩
    have hβ : 0 < t ^ 3 := by positivity
    rw [(psi_zero_cost _ hβ).2]
    have h1 : Real.log (Real.cosh (t ^ 3)) ≤ (t ^ 3) ^ 2 / 2 :=
      (Real.log_le_iff_le_exp (Real.cosh_pos _)).2 (Real.cosh_le_exp_half_sq _)
    have h2 : 1 + (t ^ 3) ^ 2 / 2 ≤ Real.cosh (t ^ 3) := by
      have hh : t ^ 3 / 2 ≤ Real.sinh (t ^ 3 / 2) := Real.self_le_sinh_iff.2 (by positivity)
      have hh2 : (t ^ 3 / 2) ^ 2 ≤ Real.sinh (t ^ 3 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hh 2
      have e : Real.cosh (t ^ 3) = Real.cosh (2 * (t ^ 3 / 2)) := by congr 1; ring
      rw [e, Real.cosh_two_mul, Real.cosh_sq]
      linarith
    have h3 := Real.le_log_one_add_of_nonneg (show 0 ≤ (t ^ 3) ^ 2 / 2 by positivity)
    have h4 := Real.log_le_log (by positivity) h2
    have h5 : (t ^ 3) ^ 2 / 2 - (t ^ 3) ^ 4 / 8 ≤
        2 * ((t ^ 3) ^ 2 / 2) / ((t ^ 3) ^ 2 / 2 + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ (t ^ 3) ^ 6 := by positivity
      nlinarith
    have h6 : (t ^ 3) ^ 4 ≤ t ^ 8 := by
      calc (t ^ 3) ^ 4 = t ^ 12 := by ring
        _ ≤ t ^ 8 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
    have h7 : 0 ≤ t ^ 8 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · exact psi_small_of_pos hc

end CausalTradingFairSubmarkets
