/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The functions `F` and the constants of a cycle

For the integer `M = M_c(β)` this file defines the two functions `F_o`, `o = ±1`, of Section 2 of
the written proof, in the form `F_o(d) = exp (o β (d - c)) G_o(d)` with `G_o` affine in `d`, and the
constants `κ_U` and `κ_D`. It proves Lemma 3 of the written proof, the identity (1.1), and the
properties of the quadratic potential `v` that replaces the count of cycles in Lemma 2.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-- The constant `κ_U = (M + 1) sinh (β (M - 2c)) / (M sinh (β (M + 1 - 2c)))`. -/
noncomputable def kapU (c β : ℝ) (M : ℕ) : ℝ :=
  ((M : ℝ) + 1) * Real.sinh (β * ((M : ℝ) - 2 * c)) /
    ((M : ℝ) * Real.sinh (β * ((M : ℝ) + 1 - 2 * c)))

/-- The constant `κ_D = (M + 1) sinh β / sinh (β (M + 1 - 2c))`. -/
noncomputable def kapD (c β : ℝ) (M : ℕ) : ℝ :=
  ((M : ℝ) + 1) * Real.sinh β / Real.sinh (β * ((M : ℝ) + 1 - 2 * c))

/-- The factor `G_o(d)` of `F_o(d)`. It is affine in `d`. -/
noncomputable def potG (c β : ℝ) (M : ℕ) (o d : ℝ) : ℝ :=
  (((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) * Real.exp (o * β) +
    (d + 1) * Real.sinh β * Real.exp (-(o * β * ((M : ℝ) - 2 * c)))) /
      Real.sinh (β * ((M : ℝ) + 1 - 2 * c))

/-- The function `F_o(d) = exp (o β (d - c)) G_o(d)`, for a relative position `o = ±1` and a depth
`d`. -/
noncomputable def potF (c β : ℝ) (M : ℕ) (o d : ℝ) : ℝ :=
  Real.exp (o * β * (d - c)) * potG c β M o d

/-- The logarithmic potential of a relative position `r` in `[-1, 1]` at depth `d`: the average of
`log F_1(d)` and `log F_{-1}(d)` with weights `(1 + r) / 2` and `(1 - r) / 2`. -/
noncomputable def potL (c β : ℝ) (M : ℕ) (r d : ℝ) : ℝ :=
  (1 + r) / 2 * Real.log (potF c β M 1 d) + (1 - r) / 2 * Real.log (potF c β M (-1) d)

/-- The quadratic potential `v(d) = -ψ d ^ 2 - (ψ + log κ_U) d` with `ψ = ψ_c(β)`. -/
noncomputable def potV (c β : ℝ) (M : ℕ) (d : ℝ) : ℝ :=
  -psi c β * d ^ 2 - (psi c β + Real.log (kapU c β M)) * d

theorem sinh_scale {a b β : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hβ : 0 < β) :
    b * Real.sinh (β * a) ≤ a * Real.sinh (β * b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  · have := (mul_sinh_lt_mul_sinh ha hab hβ).le
    linarith

section

variable {c β : ℝ} {M : ℕ}

theorem den_pos (hβ : 0 < β) (hM : 2 * c < M) : 0 < Real.sinh (β * ((M : ℝ) + 1 - 2 * c)) :=
  Real.sinh_pos_iff.2 (mul_pos hβ (by linarith))

theorem num_pos (hβ : 0 < β) (hM : 2 * c < M) : 0 < Real.sinh (β * ((M : ℝ) - 2 * c)) :=
  Real.sinh_pos_iff.2 (mul_pos hβ (by linarith))

theorem kapU_pos (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) : 0 < kapU c β M := by
  have h1 := den_pos hβ hM
  have h2 := num_pos hβ hM
  have h3 : (0 : ℝ) < M := by exact_mod_cast hM0
  unfold kapU
  positivity

theorem kapD_pos (hβ : 0 < β) (hM : 2 * c < M) : 0 < kapD c β M := by
  have h1 := den_pos hβ hM
  have h2 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  unfold kapD
  positivity

/-- Lemma 3(a) of the written proof, first half. -/
theorem potG_pos (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (o : ℝ) {d : ℝ} (h1 : -1 ≤ d)
    (h2 : d ≤ M) : 0 < potG c β M o d := by
  have h3 := den_pos hβ hM
  have h4 := num_pos hβ hM
  have h5 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have h6 : (0 : ℝ) < M := by exact_mod_cast hM0
  have h7 : 0 ≤ (M : ℝ) - d := by linarith
  have h8 : 0 ≤ d + 1 := by linarith
  refine div_pos ?_ h3
  rcases h8.eq_or_lt with h | h
  · have : 0 < (M : ℝ) - d := by linarith
    rw [← h]
    positivity
  · positivity

theorem potF_pos (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (o : ℝ) {d : ℝ} (h1 : -1 ≤ d)
    (h2 : d ≤ M) : 0 < potF c β M o d :=
  mul_pos (Real.exp_pos _) (potG_pos hβ hM hM0 o h1 h2)

/-- Lemma 3(a) of the written proof, second half. -/
theorem potG_zero (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    potG c β M o 0 = 1 := by
  have h3 := den_pos hβ hM
  have h6 : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  rw [potG, div_eq_one_iff_eq h3.ne', sub_zero, div_self h6]
  obtain ⟨y, hy⟩ : ∃ y, y = β * ((M : ℝ) - 2 * c) := ⟨_, rfl⟩
  rw [show β * ((M : ℝ) + 1 - 2 * c) = y + β by rw [hy]; ring, Real.sinh_add]
  rcases ho with rfl | rfl
  · rw [show -(1 * β * ((M : ℝ) - 2 * c)) = -y by rw [hy]; ring, ← hy,
      show 1 * β = β by ring, ← Real.cosh_add_sinh β, ← Real.cosh_sub_sinh y]
    ring
  · rw [show -(-1 * β * ((M : ℝ) - 2 * c)) = y by rw [hy]; ring, ← hy,
      show -1 * β = -β by ring, ← Real.cosh_add_sinh y, ← Real.cosh_sub_sinh β]
    ring

theorem potF_zero (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    potF c β M o 0 = Real.exp (-(o * β * c)) := by
  rw [potF, potG_zero hβ hM hM0 ho, mul_one]
  congr 1; ring

theorem potG_bot (hM0 : 0 < M) (o : ℝ) :
    potG c β M o (-1) = kapU c β M * Real.exp (o * β) := by
  have h6 : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  rw [potG, kapU]
  field_simp
  ring

theorem potG_top (o : ℝ) :
    potG c β M o M = kapD c β M * Real.exp (-(o * β * ((M : ℝ) - 2 * c))) := by
  rw [potG, kapD, sub_self]
  ring

/-- Lemma 3(b) of the written proof for the label `U`. -/
theorem potF_bot (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    potF c β M o (-1) = kapU c β M * potF c β M o 0 := by
  rw [potF_zero hβ hM hM0 ho, potF, potG_bot hM0, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- Lemma 3(b) of the written proof for the label `D`. -/
theorem potF_top (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {o : ℝ} (ho : o = 1 ∨ o = -1) :
    potF c β M o M = kapD c β M * potF c β M (-o) 0 := by
  have ho' : -o = 1 ∨ -o = -1 := by rcases ho with rfl | rfl <;> simp
  rw [potF_zero hβ hM hM0 ho', potF, potG_top, mul_left_comm, ← Real.exp_add]
  congr 2; ring

theorem potG_affine (o d : ℝ) :
    potG c β M o d = (potG c β M o (d - 1) + potG c β M o (d + 1)) / 2 := by
  simp only [potG]
  ring

/-- Lemma 3(c) of the written proof. -/
theorem potF_harmonic (o d : ℝ) :
    potF c β M o d = (Real.exp (o * β) * potF c β M o (d - 1) +
      Real.exp (-(o * β)) * potF c β M o (d + 1)) / 2 := by
  simp only [potF]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show o * β + o * β * (d - 1 - c) = o * β * (d - c) by ring,
    show -(o * β) + o * β * (d + 1 - c) = o * β * (d - c) by ring, potG_affine o d]
  ring

/-- Lemma 3(d) of the written proof, lower bound. -/
theorem potF_neg_le (hc : 0 ≤ c) (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {d : ℝ} (h0 : 0 ≤ d)
    (h2 : d ≤ M) :
    potF c β M (-1) d ≤ Real.exp (2 * β * c) * potF c β M 1 d := by
  have h3 := den_pos hβ hM
  have hA := num_pos hβ hM
  have hB : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hδ : 0 < (M : ℝ) - 2 * c := by linarith
  have key : (d + 1) * Real.sinh β * Real.sinh (β * ((M : ℝ) - 2 * c - d)) ≤
      ((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) * Real.sinh (β * (d + 1)) := by
    have hr : 0 ≤ ((M : ℝ) - d) / M := div_nonneg (by linarith) hMr.le
    have hs1 : 0 < Real.sinh (β * (d + 1)) := Real.sinh_pos_iff.2 (by positivity)
    rcases le_total ((M : ℝ) - 2 * c) d with h | h
    · have : Real.sinh (β * ((M : ℝ) - 2 * c - d)) ≤ 0 :=
        Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith))
      have h4 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d + 1) * Real.sinh β by positivity) this
      exact h4.trans (by positivity)
    · have s1 := sinh_scale zero_le_one (show (1 : ℝ) ≤ d + 1 by linarith) hβ
      rw [mul_one, one_mul] at s1
      have s2 := sinh_scale (show 0 ≤ (M : ℝ) - 2 * c - d by linarith)
        (show (M : ℝ) - 2 * c - d ≤ (M : ℝ) - 2 * c by linarith) hβ
      have s3 : Real.sinh (β * ((M : ℝ) - 2 * c - d)) ≤
          ((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) := by
        have e1 : ((M : ℝ) - 2 * c - d) / ((M : ℝ) - 2 * c) ≤ ((M : ℝ) - d) / M := by
          rw [div_le_div_iff₀ hδ hMr]
          nlinarith [mul_nonneg hc h0]
        have e2 := mul_le_mul_of_nonneg_right e1 hA.le
        refine le_trans ?_ e2
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      calc _ ≤ Real.sinh (β * (d + 1)) *
            (((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c))) :=
            mul_le_mul s1 s3 (Real.sinh_nonneg_iff.2 (mul_nonneg hβ.le (by linarith))) hs1.le
        _ = _ := by ring
  have e : Real.exp (2 * β * c) * potF c β M 1 d - potF c β M (-1) d =
      2 * Real.exp (β * c) / Real.sinh (β * ((M : ℝ) + 1 - 2 * c)) *
        (((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) * Real.sinh (β * (d + 1)) -
          (d + 1) * Real.sinh β * Real.sinh (β * ((M : ℝ) - 2 * c - d))) := by
    simp only [potF, potG]
    generalize Real.sinh (β * ((M : ℝ) - 2 * c)) = A
    generalize Real.sinh β = B
    rw [Real.sinh_eq (β * (d + 1)), Real.sinh_eq (β * ((M : ℝ) - 2 * c - d)),
      show 2 * β * c = β * c + β * c by ring,
      show 1 * β * (d - c) = β * d + -(β * c) by ring,
      show -1 * β * (d - c) = -(β * d) + β * c by ring,
      show β * (d + 1) = β * d + β by ring, neg_add,
      show β * ((M : ℝ) - 2 * c - d) = β * ((M : ℝ) - 2 * c) + -(β * d) by ring, neg_add, neg_neg,
      show 1 * β = β by ring, show -1 * β = -β by ring,
      show -(-β * ((M : ℝ) - 2 * c)) = β * ((M : ℝ) - 2 * c) by ring]
    simp only [Real.exp_add]
    have e1 : Real.exp (β * c) * Real.exp (-(β * c)) = 1 := by rw [← Real.exp_add]; simp
    generalize Real.exp (-(β * c)) = x' at *
    generalize Real.exp (β * c) = x at *
    linear_combination (x * Real.exp (β * d) * ((((M : ℝ) - d) / M * A * Real.exp β +
      (d + 1) * B * Real.exp (-(β * ((M : ℝ) - 2 * c)))) /
        Real.sinh (β * ((M : ℝ) + 1 - 2 * c)))) * e1
  have := mul_nonneg (show 0 ≤ 2 * Real.exp (β * c) /
    Real.sinh (β * ((M : ℝ) + 1 - 2 * c)) by positivity) (sub_nonneg.2 key)
  linarith

/-- Lemma 3(d) of the written proof, upper bound. -/
theorem potF_one_le (hc : 0 ≤ c) (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β) {d : ℝ} (h0 : 0 ≤ d)
    (h2 : d + 1 ≤ M) :
    potF c β M 1 d ≤ Real.exp (2 * β * c) * potF c β M (-1) d := by
  have h3 := den_pos hβ hM
  have hA := num_pos hβ hM
  have hB : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hδ : 0 < (M : ℝ) - 2 * c := by linarith
  have key : ((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) *
      Real.sinh (β * (d + 1 - 2 * c)) ≤ (d + 1) * Real.sinh β * Real.sinh (β * ((M : ℝ) - d)) := by
    have hr : 0 ≤ ((M : ℝ) - d) / M := div_nonneg (by linarith) hMr.le
    have hs1 : 0 < Real.sinh (β * ((M : ℝ) - d)) :=
      Real.sinh_pos_iff.2 (mul_pos hβ (by linarith))
    rcases le_total (d + 1) (2 * c) with h | h
    · have : Real.sinh (β * (d + 1 - 2 * c)) ≤ 0 :=
        Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith))
      have h4 := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ ((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) by positivity) this
      exact h4.trans (by positivity)
    · have s1 := sinh_scale zero_le_one (show (1 : ℝ) ≤ (M : ℝ) - d by linarith) hβ
      rw [mul_one, one_mul] at s1
      have s2 := sinh_scale (show 0 ≤ d + 1 - 2 * c by linarith)
        (show d + 1 - 2 * c ≤ (M : ℝ) - 2 * c by linarith) hβ
      have s3 : Real.sinh (β * (d + 1 - 2 * c)) ≤ (d + 1) * Real.sinh β := by
        have e1 : (d + 1 - 2 * c) * M ≤ (d + 1) * ((M : ℝ) - 2 * c) := by nlinarith
        have e2 := mul_le_mul_of_nonneg_left hf (show 0 ≤ d + 1 - 2 * c by linarith)
        have e3 := mul_le_mul_of_nonneg_right e1 hB.le
        refine le_of_mul_le_mul_left ?_ hδ
        linarith
      have s4 : ((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) ≤
          Real.sinh (β * ((M : ℝ) - d)) := by
        refine le_trans ?_ s1
        have := mul_le_mul_of_nonneg_left hf hr
        refine this.trans_eq ?_
        field_simp
      calc _ ≤ Real.sinh (β * ((M : ℝ) - d)) * ((d + 1) * Real.sinh β) :=
            mul_le_mul s4 s3 (Real.sinh_nonneg_iff.2 (mul_nonneg hβ.le (by linarith))) hs1.le
        _ = _ := by ring
  have e : Real.exp (2 * β * c) * potF c β M (-1) d - potF c β M 1 d =
      2 * Real.exp (β * c) / Real.sinh (β * ((M : ℝ) + 1 - 2 * c)) *
        ((d + 1) * Real.sinh β * Real.sinh (β * ((M : ℝ) - d)) -
          ((M : ℝ) - d) / M * Real.sinh (β * ((M : ℝ) - 2 * c)) *
            Real.sinh (β * (d + 1 - 2 * c))) := by
    simp only [potF, potG]
    generalize Real.sinh (β * ((M : ℝ) - 2 * c)) = A
    generalize Real.sinh β = B
    rw [Real.sinh_eq (β * (d + 1 - 2 * c)), Real.sinh_eq (β * ((M : ℝ) - d)),
      show 2 * β * c = β * c + β * c by ring,
      show 1 * β * (d - c) = β * d + -(β * c) by ring,
      show -1 * β * (d - c) = -(β * d) + β * c by ring,
      show 1 * β = β by ring, show -1 * β = -β by ring,
      show -(-β * ((M : ℝ) - 2 * c)) = β * M + (-(β * c) + -(β * c)) by ring,
      show -(β * ((M : ℝ) - 2 * c)) = -(β * M) + (β * c + β * c) by ring,
      show β * (d + 1 - 2 * c) = β * d + β + (-(β * c) + -(β * c)) by ring,
      show -(β * d + β + (-(β * c) + -(β * c))) = -(β * d) + -β + (β * c + β * c) by ring,
      show β * ((M : ℝ) - d) = β * M + -(β * d) by ring, neg_add, neg_neg]
    simp only [Real.exp_add]
    have e1 : Real.exp (β * c) * Real.exp (-(β * c)) = 1 := by rw [← Real.exp_add]; simp
    generalize Real.exp (-(β * c)) = x' at *
    generalize Real.exp (β * c) = x at *
    generalize Real.exp (β * d) = y at *
    generalize Real.exp (-(β * d)) = y' at *
    generalize Real.exp (β * M) = z at *
    generalize Real.exp (-(β * M)) = z' at *
    generalize Real.exp β = b at *
    generalize Real.exp (-β) = b' at *
    generalize (Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) = Q at *
    generalize ((M : ℝ) - d) / M = R
    linear_combination (y' * z * (d + 1) * B / Q * x * (x * x' + 1) -
      y * z' * (d + 1) * B / Q * x + y * R * A * b / Q * x') * e1
  have := mul_nonneg (show 0 ≤ 2 * Real.exp (β * c) /
    Real.sinh (β * ((M : ℝ) + 1 - 2 * c)) by positivity) (sub_nonneg.2 key)
  linarith

/-! ### Logarithms -/

theorem abs_log_potF_sub (hc : 0 ≤ c) (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β) {d : ℝ} (h0 : 0 ≤ d)
    (h2 : d + 1 ≤ M) :
    |Real.log (potF c β M 1 d) - Real.log (potF c β M (-1) d)| ≤ 2 * β * c := by
  have p1 := potF_pos hβ hM hM0 1 (show -1 ≤ d by linarith) (by linarith)
  have p2 := potF_pos hβ hM hM0 (-1) (show -1 ≤ d by linarith) (by linarith)
  have h3 := Real.log_le_log p1 (potF_one_le hc hβ hM hM0 hf h0 h2)
  have h4 := Real.log_le_log p2 (potF_neg_le hc hβ hM hM0 h0 (by linarith))
  rw [Real.log_mul (Real.exp_ne_zero _) p2.ne', Real.log_exp] at h3
  rw [Real.log_mul (Real.exp_ne_zero _) p1.ne', Real.log_exp] at h4
  rw [abs_le]
  constructor <;> linarith

/-- Changing the position costs at most `β c` per unit. -/
theorem potL_sub_le (hc : 0 ≤ c) (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β) (r r' : ℝ) {d : ℝ} (h0 : 0 ≤ d)
    (h2 : d + 1 ≤ M) :
    potL c β M r d - potL c β M r' d ≤ β * c * |r - r'| := by
  have e : potL c β M r d - potL c β M r' d =
      (r - r') / 2 * (Real.log (potF c β M 1 d) - Real.log (potF c β M (-1) d)) := by
    simp only [potL]; ring
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_div, abs_two]
  have := mul_le_mul_of_nonneg_left (abs_log_potF_sub hc hβ hM hM0 hf h0 h2)
    (show 0 ≤ |r - r'| / 2 by positivity)
  linarith

theorem potL_bot (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (r : ℝ) :
    potL c β M r (-1) = Real.log (kapU c β M) + potL c β M r 0 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have p1 := potF_pos hβ hM hM0 1 (show (-1 : ℝ) ≤ 0 by norm_num) hMr.le
  have p2 := potF_pos hβ hM hM0 (-1) (show (-1 : ℝ) ≤ 0 by norm_num) hMr.le
  have hk := kapU_pos hβ hM hM0
  rw [potL, potL, potF_bot hβ hM hM0 (Or.inl rfl), potF_bot hβ hM hM0 (Or.inr rfl),
    Real.log_mul hk.ne' p1.ne', Real.log_mul hk.ne' p2.ne']
  ring

theorem potL_top (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) (r : ℝ) :
    potL c β M r M = Real.log (kapD c β M) + potL c β M (-r) 0 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have p1 := potF_pos hβ hM hM0 1 (show (-1 : ℝ) ≤ 0 by norm_num) hMr.le
  have p2 := potF_pos hβ hM hM0 (-1) (show (-1 : ℝ) ≤ 0 by norm_num) hMr.le
  have hk := kapD_pos hβ hM
  rw [potL, potL, potF_top hβ hM hM0 (Or.inl rfl), potF_top hβ hM hM0 (Or.inr rfl), neg_neg,
    Real.log_mul hk.ne' p1.ne', Real.log_mul hk.ne' p2.ne']
  ring

/-- One step of the interpolated potential, replacing the randomised positions of Step 2 of
Lemma 4 of the written proof. It is the weighted inequality of arithmetic and geometric means
applied to Lemma 3(c). -/
theorem potL_step (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {r d : ℝ} (hr : |r| ≤ 1)
    (h0 : 0 ≤ d) (h2 : d + 1 ≤ M) :
    Real.exp (β * r + potL c β M r (d - 1) - potL c β M r d) +
      Real.exp (-(β * r) + potL c β M r (d + 1) - potL c β M r d) ≤ 2 := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have w1 : 0 ≤ (1 + r) / 2 := by linarith
  have w2 : 0 ≤ (1 - r) / 2 := by linarith
  have ws : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
  have pos : ∀ o e : ℝ, -1 ≤ e → e ≤ M → 0 < potF c β M o e := fun o e h h' =>
    potF_pos hβ hM hM0 o h h'
  have conv : ∀ a b : ℝ, Real.exp ((1 + r) / 2 * a + (1 - r) / 2 * b) ≤
      (1 + r) / 2 * Real.exp a + (1 - r) / 2 * Real.exp b := fun a b =>
    convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) w1 w2 ws
  have quot : ∀ o e s : ℝ, -1 ≤ e → e ≤ M → Real.exp (s + Real.log (potF c β M o e) -
      Real.log (potF c β M o d)) = Real.exp s * potF c β M o e / potF c β M o d := by
    intro o e s h h'
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (pos o e h h'),
      Real.exp_log (pos o d (by linarith) (by linarith))]
  have c1 := conv (β + Real.log (potF c β M 1 (d - 1)) - Real.log (potF c β M 1 d))
    (-β + Real.log (potF c β M (-1) (d - 1)) - Real.log (potF c β M (-1) d))
  have c2 := conv (-β + Real.log (potF c β M 1 (d + 1)) - Real.log (potF c β M 1 d))
    (β + Real.log (potF c β M (-1) (d + 1)) - Real.log (potF c β M (-1) d))
  rw [quot _ _ _ (by linarith) (by linarith), quot _ _ _ (by linarith) (by linarith)] at c1 c2
  have h3 := potF_harmonic (c := c) (β := β) (M := M) 1 d
  have h4 := potF_harmonic (c := c) (β := β) (M := M) (-1) d
  rw [one_mul] at h3
  rw [neg_one_mul, neg_neg] at h4
  have p1 := pos 1 d (by linarith) (by linarith)
  have p2 := pos (-1) d (by linarith) (by linarith)
  have q1 : Real.exp β * potF c β M 1 (d - 1) / potF c β M 1 d +
      Real.exp (-β) * potF c β M 1 (d + 1) / potF c β M 1 d = 2 := by
    rw [← add_div, div_eq_iff p1.ne']; linarith
  have q2 : Real.exp (-β) * potF c β M (-1) (d - 1) / potF c β M (-1) d +
      Real.exp β * potF c β M (-1) (d + 1) / potF c β M (-1) d = 2 := by
    rw [← add_div, div_eq_iff p2.ne']; linarith
  have e1 : β * r + potL c β M r (d - 1) - potL c β M r d =
      (1 + r) / 2 * (β + Real.log (potF c β M 1 (d - 1)) - Real.log (potF c β M 1 d)) +
      (1 - r) / 2 * (-β + Real.log (potF c β M (-1) (d - 1)) - Real.log (potF c β M (-1) d)) := by
    simp only [potL]; ring
  have e2 : -(β * r) + potL c β M r (d + 1) - potL c β M r d =
      (1 + r) / 2 * (-β + Real.log (potF c β M 1 (d + 1)) - Real.log (potF c β M 1 d)) +
      (1 - r) / 2 * (β + Real.log (potF c β M (-1) (d + 1)) - Real.log (potF c β M (-1) d)) := by
    simp only [potL]; ring
  rw [e1, e2]
  have q1' := congrArg (fun z => (1 + r) / 2 * z) q1
  have q2' := congrArg (fun z => (1 - r) / 2 * z) q2
  simp only [mul_add] at q1' q2'
  linarith

/-! ### The quadratic potential -/

theorem potV_zero : potV c β M 0 = 0 := by simp [potV]

theorem potV_bot : potV c β M (-1) = Real.log (kapU c β M) := by
  simp only [potV]; ring

/-- Equation (1.1) of the written proof, as the boundary value of `v` at `M`. -/
theorem potV_top (hc : 0 ≤ c) (hβ : 0 < β) :
    potV c β (maxDepth c β) (maxDepth c β) = Real.log (kapD c β (maxDepth c β)) := by
  have hle := (maxDepth_spec c β hc hβ).2.1
  obtain ⟨hM, hM0⟩ := base_facts hle
  have h3 := den_pos hβ hM
  have hA := num_pos hβ hM
  have hB : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hMr : (0 : ℝ) < maxDepth c β := by exact_mod_cast hM0
  rw [potV, psi, logRatio, logRatio, kapU, kapD]
  push_cast
  generalize (maxDepth c β : ℝ) = m at *
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  generalize Real.log (Real.sinh (β * (m + 1 - 2 * c))) = l1
  generalize Real.log (Real.sinh (β * (m - 2 * c))) = l2
  generalize Real.log (Real.sinh β) = l3
  generalize Real.log (m + 1) = l4
  generalize Real.log m = l5
  field_simp
  ring

theorem potV_step (d : ℝ) :
    potV c β M (d - 1) + potV c β M (d + 1) = 2 * (potV c β M d - psi c β) := by
  simp only [potV]; ring

end

end CausalTradingFairSubmarkets
