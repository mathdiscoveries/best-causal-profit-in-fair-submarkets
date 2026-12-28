/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Cycles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The algebra of the optimal market

The optimal market of Section 4 of the written proof mixes the two relative positions with weights
`ν` and `1 - ν`. This file defines the weights and the trading probabilities at the end of a cycle.
The number `τ` of Claim 1 of the written proof is not used. For `c ≥ 0`, `β > 0` and `M = M_c(β)` the
bounds `0 < ν < 1` and `ν ≤ (1 - ν) G_{-1}(M)` take the place of Claim 1, and the identity
`mix_eq_one` at the depths `-1` and `M` gives Claim 2. With `ν = g₋ / (g₋ - g₊)`, where `g_o` is the slope
of the affine function `G_o`, the mixture `ν G_1 + (1 - ν) G_{-1}` is identically `1`. The last
probability is legitimate because `G_1(M) G_{-1}(M) = κ_D ^ 2 ≤ 1`.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- The weight `ν` of the relative position `1`. -/
noncomputable def nu (c β : ℝ) (M : ℕ) : ℝ :=
  (potG c β M (-1) 1 - 1) / (potG c β M (-1) 1 - potG c β M 1 1)

/-- The weight of a relative position: `ν` for `1` and `1 - ν` for `-1`. -/
noncomputable def wt (c β : ℝ) (M : ℕ) (o : ℤˣ) : ℝ :=
  if o = 1 then nu c β M else 1 - nu c β M

/-- The probability of a switch from `1` to `-1` after a cycle with label `U`. -/
noncomputable def switchU (c β : ℝ) (M : ℕ) : ℝ := 1 - 1 / potG c β M 1 (-1)

/-- The probability of a switch from `1` to `-1` after a cycle with label `D`. -/
noncomputable def switchD (c β : ℝ) (M : ℕ) : ℝ :=
  1 - nu c β M / ((1 - nu c β M) * potG c β M (-1) M)

section

variable {c β : ℝ} {M : ℕ}

theorem potG_linear (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {o : ℝ} (ho : o = 1 ∨ o = -1)
    (d : ℝ) : potG c β M o d = 1 + (potG c β M o 1 - 1) * d := by
  have h0 := potG_zero hβ hM hM0 ho
  have h1 : potG c β M o d = (1 - d) * potG c β M o 0 + d * potG c β M o 1 := by
    simp only [potG]; ring
  rw [h1, h0]; ring

theorem slope_neg_pos (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β) : 0 < potG c β M (-1) 1 - 1 := by
  have h3 := den_pos hβ hM
  have hB : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have e : potG c β M (-1) 1 - 1 = potG c β M (-1) 1 - potG c β M (-1) 0 := by
    rw [potG_zero hβ hM hM0 (Or.inr rfl)]
  have e2 : potG c β M (-1) 1 - potG c β M (-1) 0 =
      (Real.sinh β * Real.exp (β * ((M : ℝ) - 2 * c)) -
        Real.sinh (β * ((M : ℝ) - 2 * c)) / M * Real.exp (-β)) /
          Real.sinh (β * ((M : ℝ) + 1 - 2 * c)) := by
    simp only [potG]
    rw [show -(-1 * β * ((M : ℝ) - 2 * c)) = β * ((M : ℝ) - 2 * c) by ring,
      show -1 * β = -β by ring]
    ring
  rw [e, e2]
  refine div_pos (sub_pos.2 ?_) h3
  have h4 : Real.sinh (β * ((M : ℝ) - 2 * c)) / M ≤ Real.sinh β := by
    rw [div_le_iff₀ hMr]; linarith
  have h5 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h6 : 1 < Real.exp (β * ((M : ℝ) - 2 * c)) :=
    Real.one_lt_exp_iff.2 (mul_pos hβ (by linarith))
  calc _ ≤ Real.sinh β * Real.exp (-β) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ < Real.sinh β * Real.exp (β * ((M : ℝ) - 2 * c)) :=
      mul_lt_mul_of_pos_left (h5.trans h6) hB

theorem slope_one_neg (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) :
    potG c β M 1 1 - 1 < 0 := by
  have h3 := den_pos hβ hM
  have hA := num_pos hβ hM
  have hB : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have e : potG c β M 1 1 - 1 = potG c β M 1 1 - potG c β M 1 0 := by
    rw [potG_zero hβ hM hM0 (Or.inl rfl)]
  obtain ⟨y, hy⟩ : ∃ y, y = β * ((M : ℝ) - 2 * c) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact mul_pos hβ (by linarith)
  have e2 : potG c β M 1 1 - potG c β M 1 0 =
      (M * Real.sinh β * Real.exp (-y) - Real.sinh y * Real.exp β) /
          (M * Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) := by
    simp only [potG]
    rw [show -(1 * β * ((M : ℝ) - 2 * c)) = -y by rw [hy]; ring, ← hy,
      show 1 * β = β by ring]
    field_simp
    ring
  rw [e, e2]
  refine div_neg_of_neg_of_pos (sub_neg.2 ?_) (by positivity)
  rw [show β * ((M : ℝ) + 1 - 2 * c) = y + β by rw [hy]; ring, Real.sinh_add] at hg
  rw [← hy] at hA
  have h4 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h5 : Real.cosh y - 1 < Real.sinh y := by
    have := Real.cosh_sub_sinh y
    linarith
  have h6 : (M : ℝ) * Real.sinh β ≤
      Real.sinh y * Real.cosh β + (Real.cosh y - 1) * Real.sinh β := by linarith
  have h7 : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have h8 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-y)).le
  have h9 : 0 ≤ Real.sinh y * Real.cosh β + (Real.cosh y - 1) * Real.sinh β :=
    add_nonneg (mul_pos hA (Real.cosh_pos β)).le (mul_nonneg (by linarith) hB.le)
  have h10 := mul_le_mul_of_nonneg_left h4.le h9
  have h11 := mul_lt_mul_of_pos_right h5 hB
  rw [← Real.cosh_add_sinh β]
  linarith

/-- The two slopes have opposite signs, so `ν` lies strictly between `0` and `1`. -/
theorem nu_mem (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) :
    0 < nu c β M ∧ nu c β M < 1 := by
  have h1 := slope_neg_pos hβ hM hM0 hf
  have h2 := slope_one_neg hβ hM hM0 hg
  have h3 : 0 < potG c β M (-1) 1 - potG c β M 1 1 := by linarith
  exact ⟨div_pos h1 h3, (div_lt_one h3).2 (by linarith)⟩

/-- Claim 2 of the written proof, at every depth. -/
theorem mix_eq_one (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) (d : ℝ) :
    nu c β M * potG c β M 1 d + (1 - nu c β M) * potG c β M (-1) d = 1 := by
  have h1 := slope_neg_pos hβ hM hM0 hf
  have h2 := slope_one_neg hβ hM hM0 hg
  have h3 : potG c β M (-1) 1 - potG c β M 1 1 ≠ 0 := by linarith
  rw [potG_linear hβ hM hM0 (Or.inl rfl) d, potG_linear hβ hM hM0 (Or.inr rfl) d, nu]
  field_simp
  ring

theorem one_le_potG_bot (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) :
    1 ≤ potG c β M 1 (-1) := by
  have h2 := slope_one_neg hβ hM hM0 hg
  rw [potG_linear hβ hM hM0 (Or.inl rfl)]
  linarith

/-- The step `p_D ≥ ν` after Claim 2 of the written proof. `switchD_mem` uses it to show that the
switching probability after the label `D` is nonnegative. -/
theorem nu_le_top (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) :
    nu c β M ≤ (1 - nu c β M) * potG c β M (-1) M := by
  have h1 := slope_neg_pos hβ hM hM0 hf
  have h2 := slope_one_neg hβ hM hM0 hg
  have h3 : 0 < potG c β M (-1) 1 - potG c β M 1 1 := by linarith
  have hk : kapD c β M ≤ 1 := (div_le_one (den_pos hβ hM)).2 hg
  have hk0 := kapD_pos hβ hM
  have hprod : potG c β M 1 M * potG c β M (-1) M ≤ 1 := by
    rw [potG_top, potG_top, mul_mul_mul_comm, ← Real.exp_add]
    rw [show -(1 * β * ((M : ℝ) - 2 * c)) + -(-1 * β * ((M : ℝ) - 2 * c)) = 0 by ring,
      Real.exp_zero, mul_one]
    nlinarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  rw [potG_linear hβ hM hM0 (Or.inl rfl) M, potG_linear hβ hM hM0 (Or.inr rfl) M] at hprod
  rw [potG_linear hβ hM hM0 (Or.inr rfl) M, nu]
  generalize potG c β M (-1) 1 = p at *
  generalize potG c β M 1 1 = q at *
  have h4 : (p - 1) + (q - 1) + M * ((p - 1) * (q - 1)) ≤ 0 := by
    have h5 : M * ((p - 1) + (q - 1) + M * ((p - 1) * (q - 1))) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h5 hMr
  have e : 1 - (p - 1) / (p - q) = (1 - q) / (p - q) := by field_simp; ring
  rw [e, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) h3.le

theorem switchU_mem (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) :
    0 ≤ switchU c β M ∧ switchU c β M ≤ 1 := by
  have h1 := one_le_potG_bot hβ hM hM0 hg
  have h2 : 1 / potG c β M 1 (-1) ≤ 1 := (div_le_one (by linarith)).2 h1
  have h3 : 0 ≤ 1 / potG c β M 1 (-1) := by positivity
  constructor <;> unfold switchU <;> linarith

theorem switchD_mem (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M)
    (hf : Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ M * Real.sinh β)
    (hg : ((M : ℝ) + 1) * Real.sinh β ≤ Real.sinh (β * ((M : ℝ) + 1 - 2 * c))) :
    0 ≤ switchD c β M ∧ switchD c β M ≤ 1 := by
  obtain ⟨n0, n1⟩ := nu_mem hβ hM hM0 hf hg
  have h1 := nu_le_top hβ hM hM0 hf hg
  have h2 : nu c β M / ((1 - nu c β M) * potG c β M (-1) M) ≤ 1 :=
    (div_le_one (n0.trans_le h1)).2 h1
  have h3 : 0 ≤ nu c β M / ((1 - nu c β M) * potG c β M (-1) M) :=
    div_nonneg n0.le (n0.trans_le h1).le
  constructor <;> unfold switchD <;> linarith

/-- For a relative position `±1` the potential is the logarithm of `F`. -/
theorem potL_unit (o : ℤˣ) (d : ℝ) : potL c β M ((o : ℤ) : ℝ) d =
    Real.log (potF c β M ((o : ℤ) : ℝ) d) := by
  rcases Int.units_eq_one_or o with rfl | rfl
  · simp [potL]
  · norm_num [potL]

theorem unit_cases (o : ℤˣ) : ((o : ℤ) : ℝ) = 1 ∨ ((o : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or o with rfl | rfl <;> simp

/-- Equation (2.1) of the written proof: a relative position held during one tick multiplies the
likelihood ratio by a ratio of values of `G`. -/
theorem potG_mul_exp_score (hβ : 0 < β) (hM : 2 * c < M) (hM0 : 0 < M) {z : ℤˣ × ℤ}
    (h0 : 0 ≤ z.2) (h1 : z.2 + 1 ≤ M) (o u : ℤˣ) :
    potG c β M ((o : ℤ) : ℝ) z.2 * Real.exp (score c β M z (((z.1 * o : ℤˣ) : ℤ) : ℝ) u) =
      potG c β M ((o : ℤ) : ℝ) ((z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) : ℝ) := by
  have hz0 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hz1 : (z.2 : ℝ) + 1 ≤ M := by exact_mod_cast h1
  have hy : -1 ≤ (((z.1 * u : ℤˣ) : ℤ) : ℝ) ∧ (((z.1 * u : ℤˣ) : ℤ) : ℝ) ≤ 1 := by
    rcases unit_cases (z.1 * u) with h | h <;> rw [h] <;> norm_num
  have hs : (((z.1 : ℤˣ) : ℤ) : ℝ) * (((z.1 : ℤˣ) : ℤ) : ℝ) = 1 := by
    rcases unit_cases z.1 with h | h <;> rw [h] <;> norm_num
  have e1 : ((z.1 : ℤ) : ℝ) * (((z.1 * o : ℤˣ) : ℤ) : ℝ) = ((o : ℤ) : ℝ) := by
    push_cast
    rw [← mul_assoc, hs, one_mul]
  have p1 := potG_pos hβ hM hM0 ((o : ℤ) : ℝ) (show (-1 : ℝ) ≤ z.2 by linarith) (by linarith)
  have p2 := potG_pos hβ hM hM0 ((o : ℤ) : ℝ)
    (show (-1 : ℝ) ≤ ((z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) : ℝ) by push_cast at hy ⊢; linarith)
    (by push_cast at hy ⊢; linarith)
  rw [score_eq hβ hM hM0, e1, potL_unit, potL_unit, potF, potF,
    Real.log_mul (Real.exp_ne_zero _) p2.ne', Real.log_mul (Real.exp_ne_zero _) p1.ne',
    Real.log_exp, Real.log_exp]
  have e2 : β * (((z.1 * o : ℤˣ) : ℤ) : ℝ) * ((u : ℤ) : ℝ) +
      (((o : ℤ) : ℝ) * β * (((z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) : ℝ) - c) +
        Real.log (potG c β M ((o : ℤ) : ℝ) ((z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) : ℝ))) -
      (((o : ℤ) : ℝ) * β * ((z.2 : ℝ) - c) + Real.log (potG c β M ((o : ℤ) : ℝ) z.2)) =
      Real.log (potG c β M ((o : ℤ) : ℝ) ((z.2 - ((z.1 * u : ℤˣ) : ℤ) : ℤ) : ℝ)) -
        Real.log (potG c β M ((o : ℤ) : ℝ) z.2) := by
    push_cast; ring
  rw [e2, Real.exp_sub, Real.exp_log p2, Real.exp_log p1, mul_div_cancel₀ _ p1.ne']

end

end CausalTradingFairSubmarkets
