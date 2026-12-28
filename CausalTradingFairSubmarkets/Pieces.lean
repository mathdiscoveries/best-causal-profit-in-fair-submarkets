/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Breakpoints
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The function `ψ_c` is convex and continuously differentiable

Throughout `c ≥ 0` and `β > 0`. On each interval where `M_c(β) = j` the function `ψ_c` is the smooth function `psiPiece c j`. At a
breakpoint two neighbouring pieces agree together with their derivatives
(`psiPiece_eq_of_root`, `psiPieceSlope_eq_of_root`). The derivative of `ψ_c` is `psiSlope c`, it is
continuous and nondecreasing, and `ψ_c(β) - w_c β` tends to `-r_c log 2` as `β → ∞`.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

/-- The smooth function with which `ψ_c` agrees where `M_c(β) = j`. -/
noncomputable def psiPiece (c : ℝ) (j : ℕ) (β : ℝ) : ℝ :=
  logRatio c (j + 1) β / (j : ℝ) - logRatio c j β / ((j : ℝ) + 1)

/-- The derivative of `psiPiece c j`. -/
noncomputable def psiPieceSlope (c : ℝ) (j : ℕ) (β : ℝ) : ℝ :=
  ratioSlope (((j + 1 : ℕ) : ℝ) - 2 * c) β / (j : ℝ) - ratioSlope ((j : ℝ) - 2 * c) β / ((j : ℝ) + 1)

/-- The derivative of `ψ_c`. -/
noncomputable def psiSlope (c β : ℝ) : ℝ := psiPieceSlope c (maxDepth c β) β

/-- Where `M_c(β) = j`, `ψ_c` is the piece of index `j`. -/
theorem psi_eq_piece (c β : ℝ) : psi c β = psiPiece c (maxDepth c β) β := rfl

/-- Differentiability of the pieces. -/
theorem hasDerivAt_psiPiece {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β) :
    HasDerivAt (psiPiece c j) (psiPieceSlope c j β) β :=
  ((hasDerivAt_logRatio (by push_cast; linarith) (Nat.succ_pos j) hβ).div_const _).sub
    ((hasDerivAt_logRatio hj hj0 hβ).div_const _)

/-- The derivative of `ratioSlope a`. -/
theorem hasDerivAt_ratioSlope {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    HasDerivAt (ratioSlope a) (1 / Real.sinh β ^ 2 - a ^ 2 / Real.sinh (β * a) ^ 2) β := by
  have h1 : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have h2 : 0 < Real.sinh (β * a) := Real.sinh_pos_iff.2 (by positivity)
  have e1 : HasDerivAt (fun b : ℝ => a * Real.cosh (b * a))
      (a * (Real.sinh (β * a) * (1 * a))) β :=
    (((hasDerivAt_id β).mul_const a).cosh).const_mul a
  have e2 : HasDerivAt (fun b : ℝ => Real.sinh (b * a)) (Real.cosh (β * a) * (1 * a)) β :=
    ((hasDerivAt_id β).mul_const a).sinh
  have h := (e1.div e2 h2.ne').sub ((Real.hasDerivAt_cosh β).div (Real.hasDerivAt_sinh β) h1.ne')
  refine h.congr_deriv ?_
  have c1 := Real.cosh_sq β
  have c2 := Real.cosh_sq (β * a)
  generalize Real.sinh (β * a) = A at *
  generalize Real.cosh (β * a) = B at *
  field_simp
  rw [c1, c2]
  ring

/-- Continuity of the derivative of a piece. -/
theorem continuousAt_psiPieceSlope {c β : ℝ} {j : ℕ} (hj : 2 * c < j) (hβ : 0 < β) :
    ContinuousAt (psiPieceSlope c j) β :=
  ((hasDerivAt_ratioSlope (by push_cast; linarith) hβ).continuousAt.div_const _).sub
    ((hasDerivAt_ratioSlope (by linarith) hβ).continuousAt.div_const _)

/-- The function `a / sinh (β a)` is nonincreasing in `a`. -/
theorem div_sinh_sq_antitone {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) :
    b ^ 2 / Real.sinh (β * b) ^ 2 ≤ a ^ 2 / Real.sinh (β * a) ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : 0 < Real.sinh (β * a) := Real.sinh_pos_iff.2 (by positivity)
  have h2 : 0 < Real.sinh (β * b) := Real.sinh_pos_iff.2 (by positivity)
  have h : b * Real.sinh (β * a) ≤ a * Real.sinh (β * b) := by
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · exact (mul_sinh_lt_mul_sinh ha hab hβ).le
  rw [← div_pow, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ h2 h1).2 h) 2

/-- Each piece has a nondecreasing derivative. This replaces the proof of convexity by duality in
Section 5 of the written proof. -/
theorem psiPieceSlope_monotoneOn {c : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) :
    MonotoneOn (psiPieceSlope c j) (Set.Ioi 0) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun β hβ => (continuousAt_psiPieceSlope hj hβ).continuousWithinAt) ?_ ?_
  · intro β hβ
    rw [interior_Ioi] at hβ
    exact (((hasDerivAt_ratioSlope (by push_cast; linarith) hβ).div_const _).sub
      ((hasDerivAt_ratioSlope (by linarith) hβ).div_const _)).differentiableAt.differentiableWithinAt
  · intro β hβ
    rw [interior_Ioi] at hβ
    have hβ : 0 < β := hβ
    have hd := ((hasDerivAt_ratioSlope (a := ((j + 1 : ℕ) : ℝ) - 2 * c)
      (by push_cast; linarith) hβ).div_const (j : ℝ)).sub
      ((hasDerivAt_ratioSlope (a := (j : ℝ) - 2 * c) (by linarith) hβ).div_const ((j : ℝ) + 1))
    have hd' : HasDerivAt (psiPieceSlope c j) _ β := hd
    rw [hd'.deriv]
    have hA := div_sinh_sq_antitone (a := (j : ℝ) - 2 * c) (b := ((j + 1 : ℕ) : ℝ) - 2 * c)
      (by linarith) (by push_cast; linarith) hβ
    have hB := div_sinh_sq_antitone (a := 1) (b := ((j + 1 : ℕ) : ℝ) - 2 * c)
      one_pos (by push_cast; linarith) hβ
    rw [mul_one, one_pow] at hB
    set X := (((j + 1 : ℕ) : ℝ) - 2 * c) ^ 2 / Real.sinh (β * (((j + 1 : ℕ) : ℝ) - 2 * c)) ^ 2
    set Y := ((j : ℝ) - 2 * c) ^ 2 / Real.sinh (β * ((j : ℝ) - 2 * c)) ^ 2
    set Z := 1 / Real.sinh β ^ 2
    have : (Z - X) / (j : ℝ) - (Z - Y) / ((j : ℝ) + 1) =
        ((Z - X) + (j : ℝ) * (Y - X)) / ((j : ℝ) * ((j : ℝ) + 1)) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (add_nonneg (sub_nonneg.2 hB) (mul_nonneg hj'.le (sub_nonneg.2 hA)))
      (by positivity)

section Root

variable {c β : ℝ} {j : ℕ}

/-- Identity (8.1) of the written proof at a zero of `S_j`. -/
theorem sinh_mul_of_root (hr : Real.sinh (β * ((j : ℝ) - 2 * c)) = (j : ℝ) * Real.sinh β) :
    Real.sinh (β * ((j : ℝ) - 2 * c) - β) * Real.sinh (β * ((j : ℝ) - 2 * c) + β) =
      ((j : ℝ) ^ 2 - 1) * Real.sinh β ^ 2 := by
  rw [Real.sinh_sub, Real.sinh_add]
  have c1 := Real.cosh_sq β
  have c2 := Real.cosh_sq (β * ((j : ℝ) - 2 * c))
  calc _ = Real.sinh (β * ((j : ℝ) - 2 * c)) ^ 2 * Real.cosh β ^ 2 -
        Real.cosh (β * ((j : ℝ) - 2 * c)) ^ 2 * Real.sinh β ^ 2 := by ring
    _ = _ := by rw [c1, c2, hr]; ring

/-- Two neighbouring pieces agree at the breakpoint. -/
theorem psiPiece_eq_of_root (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β)
    (hr : logRatio c (j + 1) β = 0) : psiPiece c j β = psiPiece c (j + 1) β := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hr' := (logRatio_eq_zero_iff (c := c) (j := j + 1) (by push_cast; linarith)
    (Nat.succ_pos j) hβ).1 hr
  have h := sinh_mul_of_root hr'
  have e1 : β * (((j + 1 : ℕ) : ℝ) - 2 * c) - β = β * ((j : ℝ) - 2 * c) := by push_cast; ring
  have e2 : β * (((j + 1 : ℕ) : ℝ) - 2 * c) + β = β * (((j + 1 + 1 : ℕ) : ℝ) - 2 * c) := by
    push_cast; ring
  rw [e1, e2] at h
  have p1 : 0 < Real.sinh (β * ((j : ℝ) - 2 * c)) :=
    Real.sinh_pos_iff.2 (mul_pos hβ (by linarith))
  have p2 : 0 < Real.sinh (β * (((j + 1 + 1 : ℕ) : ℝ) - 2 * c)) :=
    Real.sinh_pos_iff.2 (mul_pos hβ (by push_cast; linarith))
  have hsum : logRatio c j β + logRatio c (j + 1 + 1) β = 0 := by
    rw [logRatio, logRatio, ← Real.log_mul (by positivity) (by positivity), div_mul_div_comm, h]
    have : (((j + 1 : ℕ) : ℝ) ^ 2 - 1) * Real.sinh β ^ 2 /
        ((j : ℝ) * Real.sinh β * (((j + 1 + 1 : ℕ) : ℝ) * Real.sinh β)) = 1 := by
      push_cast
      field_simp
      ring
    rw [this, Real.log_one]
  rw [psiPiece, psiPiece, hr, show logRatio c (j + 1 + 1) β = -logRatio c j β by linarith]
  push_cast
  field_simp
  ring

/-- The derivatives of two neighbouring pieces agree at the breakpoint. -/
theorem psiPieceSlope_eq_of_root (hj : 2 * c < j) (hj0 : 0 < j) (hβ : 0 < β)
    (hr : logRatio c (j + 1) β = 0) : psiPieceSlope c j β = psiPieceSlope c (j + 1) β := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hr' := (logRatio_eq_zero_iff (c := c) (j := j + 1) (by push_cast; linarith)
    (Nat.succ_pos j) hβ).1 hr
  have h := sinh_mul_of_root hr'
  have p1 : 0 < Real.sinh (β * (((j + 1 : ℕ) : ℝ) - 2 * c) - β) := by
    refine Real.sinh_pos_iff.2 ?_
    have : β * (((j + 1 : ℕ) : ℝ) - 2 * c) - β = β * ((j : ℝ) - 2 * c) := by push_cast; ring
    rw [this]
    exact mul_pos hβ (by linarith)
  have p2 : 0 < Real.sinh (β * (((j + 1 : ℕ) : ℝ) - 2 * c) + β) :=
    Real.sinh_pos_iff.2 (by
      have : 0 < β * (((j + 1 : ℕ) : ℝ) - 2 * c) := mul_pos hβ (by push_cast; linarith)
      linarith)
  have p3 : 0 < Real.sinh (β * (((j + 1 : ℕ) : ℝ) - 2 * c)) := by rw [hr']; positivity
  set a : ℝ := ((j + 1 : ℕ) : ℝ) - 2 * c with ha
  have e1 : β * ((j : ℝ) - 2 * c) = β * a - β := by rw [ha]; push_cast; ring
  have e2 : β * (((j + 1 + 1 : ℕ) : ℝ) - 2 * c) = β * a + β := by rw [ha]; push_cast; ring
  have e3 : (j : ℝ) - 2 * c = a - 1 := by rw [ha]; push_cast; ring
  have e4 : ((j + 1 + 1 : ℕ) : ℝ) - 2 * c = a + 1 := by rw [ha]; push_cast; ring
  have e5 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [e5] at h hr'
  have hsum : ratioSlope (a - 1) β + ratioSlope (a + 1) β =
      2 * ((j : ℝ) + 1) ^ 2 / (((j : ℝ) + 1) ^ 2 - 1) * ratioSlope a β := by
    have q : ((j : ℝ) + 1) ^ 2 - 1 = (j : ℝ) * ((j : ℝ) + 2) := by ring
    have h0 : Real.sinh (β * a - β) * Real.sinh (β * a + β) =
        (j : ℝ) * ((j : ℝ) + 2) * Real.sinh β ^ 2 := by rw [h, q]
    have k1 : ratioSlope (a - 1) β + ratioSlope (a + 1) β =
        ((a - 1) * Real.cosh (β * a - β) * Real.sinh (β * a + β) +
          (a + 1) * Real.cosh (β * a + β) * Real.sinh (β * a - β)) /
          (Real.sinh (β * a - β) * Real.sinh (β * a + β)) -
          2 * (Real.cosh β / Real.sinh β) := by
      rw [ratioSlope, ratioSlope, show β * (a - 1) = β * a - β by ring,
        show β * (a + 1) = β * a + β by ring]
      generalize Real.sinh (β * a - β) = A at *
      generalize Real.sinh (β * a + β) = B at *
      field_simp
      ring
    have k2 : (a - 1) * Real.cosh (β * a - β) * Real.sinh (β * a + β) +
        (a + 1) * Real.cosh (β * a + β) * Real.sinh (β * a - β) =
          2 * a * Real.sinh (β * a) * Real.cosh (β * a) - 2 * Real.sinh β * Real.cosh β := by
      rw [Real.cosh_sub, Real.cosh_add, Real.sinh_sub, Real.sinh_add]
      have c1 := Real.cosh_sq β
      have c2 := Real.cosh_sq (β * a)
      linear_combination (2 * a * Real.sinh (β * a) * Real.cosh (β * a)
        ) * c1 - (2 * Real.sinh β * Real.cosh β) * c2
    rw [k1, k2, h0, q, ratioSlope, hr']
    field_simp
    ring
  rw [psiPieceSlope, psiPieceSlope, e3, e4, ← ha,
    show ratioSlope (a + 1) β = 2 * ((j : ℝ) + 1) ^ 2 / (((j : ℝ) + 1) ^ 2 - 1) * ratioSlope a β -
      ratioSlope (a - 1) β by linarith, show ((j : ℝ) + 1) ^ 2 - 1 = (j : ℝ) * ((j : ℝ) + 2) by ring,
    e5]
  field_simp
  ring

end Root

/-! ### Gluing -/

/-- Recognition of `M_c(β)` from two signs. -/
theorem maxDepth_eq {c β : ℝ} {j : ℕ} (hc : 0 ≤ c) (hβ : 0 < β) (hj : baseDepth c ≤ j)
    (h1 : logRatio c j β ≤ 0) (h2 : 0 < logRatio c (j + 1) β) : maxDepth c β = j := by
  have h3 := (le_maxDepth_iff hc hβ hj).2 h1
  have h4 := (le_maxDepth_iff hc hβ (show baseDepth c ≤ j + 1 by omega)).not.2 (not_le.2 h2)
  omega

/-- The value `S_m` at `m = ⌊2c⌋ + 1` is never positive. -/
theorem logRatio_base_nonpos {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) :
    logRatio c (baseDepth c) β ≤ 0 :=
  (le_maxDepth_iff hc hβ le_rfl).1 (maxDepth_spec c β hc hβ).2.1

/-- Continuity of `S_j` in the form used for eventual signs. -/
theorem continuousAt_logRatio {c β : ℝ} {j : ℕ} (hj : baseDepth c ≤ j) (hβ : 0 < β) :
    ContinuousAt (logRatio c j) β :=
  (hasDerivAt_logRatio ((lt_baseDepth c).trans_le (by exact_mod_cast hj))
    ((baseDepth_pos c).trans_le hj) hβ).continuousAt

/-- Local behaviour of `M_c`: either it is constant near `β`, or `β` is a breakpoint. -/
theorem maxDepth_local {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) :
    (∀ᶠ b in 𝓝 β, maxDepth c b = maxDepth c β) ∨
      ∃ j : ℕ, baseDepth c ≤ j ∧ maxDepth c β = j + 1 ∧ logRatio c (j + 1) β = 0 ∧
        (∀ᶠ b in 𝓝[≤] β, maxDepth c b = j + 1) ∧ ∀ᶠ b in 𝓝[>] β, maxDepth c b = j := by
  obtain ⟨-, hle, h1, h2⟩ := maxDepth_spec c β hc hβ
  have hpos : ∀ᶠ b in 𝓝 β, 0 < b := Ioi_mem_nhds hβ
  have hnext : ∀ᶠ b in 𝓝 β, 0 < logRatio c (maxDepth c β + 1) b :=
    (continuousAt_logRatio (by omega) hβ).eventually (lt_mem_nhds h2)
  rcases h1.lt_or_eq with h1 | h1
  · left
    have hthis : ∀ᶠ b in 𝓝 β, logRatio c (maxDepth c β) b < 0 :=
      (continuousAt_logRatio hle hβ).eventually (gt_mem_nhds h1)
    filter_upwards [hpos, hnext, hthis] with b hb h3 h4
    exact maxDepth_eq hc hb hle h4.le h3
  · rcases hle.eq_or_lt with hm | hm
    · left
      filter_upwards [hpos, hnext] with b hb h3
      exact maxDepth_eq hc hb hle (hm ▸ logRatio_base_nonpos hc hb) h3
    · right
      obtain ⟨j, hj⟩ : ∃ j, maxDepth c β = j + 1 := ⟨maxDepth c β - 1, by omega⟩
      rw [hj] at h1 hnext hm
      have hjb : baseDepth c ≤ j := by omega
      have hmono := logRatio_strictMonoOn (one_lt_sub hm) (Nat.succ_pos j)
      have hjneg : logRatio c j β < 0 := by
        by_contra hcon
        have := logRatio_succ_pos ((lt_baseDepth c).trans_le (by exact_mod_cast hjb))
          ((baseDepth_pos c).trans_le hjb) hβ (not_lt.1 hcon)
        linarith
      refine ⟨j, hjb, hj, h1, ?_, ?_⟩
      · filter_upwards [nhdsWithin_le_nhds hpos, nhdsWithin_le_nhds hnext, self_mem_nhdsWithin]
          with b hb h3 h4
        exact maxDepth_eq hc hb hm.le (h1 ▸ hmono.monotoneOn hb hβ h4) h3
      · have hthis : ∀ᶠ b in 𝓝 β, logRatio c j b < 0 :=
          (continuousAt_logRatio hjb hβ).eventually (gt_mem_nhds hjneg)
        filter_upwards [nhdsWithin_le_nhds hpos, nhdsWithin_le_nhds hthis, self_mem_nhdsWithin]
          with b hb h3 h4
        exact maxDepth_eq hc hb hjb h3.le (h1 ▸ hmono hβ hb h4)

/-- Data on an index `j ≥ m`. -/
theorem base_facts {c : ℝ} {j : ℕ} (hj : baseDepth c ≤ j) : 2 * c < j ∧ 0 < j :=
  ⟨(lt_baseDepth c).trans_le (by exact_mod_cast hj), (baseDepth_pos c).trans_le hj⟩

/-- The function `ψ_c` is differentiable with derivative `psiSlope c`. -/
theorem hasDerivAt_psi {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) :
    HasDerivAt (psi c) (psiSlope c β) β := by
  have hle := (maxDepth_spec c β hc hβ).2.1
  rcases maxDepth_local hc hβ with h | ⟨j, hjb, hj, hr, h1, h2⟩
  · obtain ⟨f1, f2⟩ := base_facts hle
    refine (hasDerivAt_psiPiece f1 f2 hβ).congr_of_eventuallyEq ?_
    filter_upwards [h] with b hb
    rw [psi_eq_piece, hb]
  · obtain ⟨f1, f2⟩ := base_facts hjb
    have hval := psiPiece_eq_of_root f1 f2 hβ hr
    have hsl := psiPieceSlope_eq_of_root f1 f2 hβ hr
    have hpsi : psi c β = psiPiece c (j + 1) β := by rw [psi_eq_piece, hj]
    have left : HasDerivWithinAt (psi c) (psiSlope c β) (Set.Iic β) β := by
      rw [psiSlope, hj]
      refine ((hasDerivAt_psiPiece (j := j + 1) (by push_cast; linarith) (Nat.succ_pos j)
        hβ).hasDerivWithinAt).congr_of_eventuallyEq ?_ hpsi
      filter_upwards [h1] with b hb
      rw [psi_eq_piece, hb]
    have right : HasDerivWithinAt (psi c) (psiSlope c β) (Set.Ioi β) β := by
      rw [psiSlope, hj, ← hsl]
      refine ((hasDerivAt_psiPiece f1 f2 hβ).hasDerivWithinAt).congr_of_eventuallyEq ?_
        (hpsi.trans hval.symm)
      filter_upwards [h2] with b hb
      rw [psi_eq_piece, hb]
    have := left.union right
    rwa [Set.Iic_union_Ioi, hasDerivWithinAt_univ] at this

/-- The derivative of `ψ_c` is continuous. -/
theorem continuousAt_psiSlope {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) :
    ContinuousAt (psiSlope c) β := by
  have hle := (maxDepth_spec c β hc hβ).2.1
  rcases maxDepth_local hc hβ with h | ⟨j, hjb, hj, hr, h1, h2⟩
  · refine (continuousAt_psiPieceSlope (base_facts hle).1 hβ).congr_of_eventuallyEq ?_
    filter_upwards [h] with b hb
    rw [psiSlope, hb]
  · obtain ⟨f1, f2⟩ := base_facts hjb
    have hsl := psiPieceSlope_eq_of_root f1 f2 hβ hr
    have hval : psiSlope c β = psiPieceSlope c (j + 1) β := by rw [psiSlope, hj]
    have left : ContinuousWithinAt (psiSlope c) (Set.Iic β) β := by
      refine (continuousAt_psiPieceSlope (j := j + 1) (by push_cast; linarith)
        hβ).continuousWithinAt.congr_of_eventuallyEq ?_ hval
      filter_upwards [h1] with b hb
      rw [psiSlope, hb]
    have right : ContinuousWithinAt (psiSlope c) (Set.Ioi β) β := by
      refine (continuousAt_psiPieceSlope f1 hβ).continuousWithinAt.congr_of_eventuallyEq ?_
        (hval.trans hsl.symm)
      filter_upwards [h2] with b hb
      rw [psiSlope, hb]
    have := left.union right
    rwa [Set.Iic_union_Ioi, continuousWithinAt_univ] at this

/-- The integer `M_c(β)` does not increase with `β`. -/
theorem maxDepth_antitone {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) :
    maxDepth c y ≤ maxDepth c x := by
  have hy := hx.trans_le hxy
  have hle := (maxDepth_spec c y hc hy).2.1
  rcases hle.eq_or_lt with h | h
  · rw [← h]; exact (maxDepth_spec c x hc hx).2.1
  · refine (le_maxDepth_iff hc hx hle).2 (le_trans ?_ (maxDepth_spec c y hc hy).2.2.1)
    exact (logRatio_strictMonoOn (one_lt_sub h) (by omega)).monotoneOn hx hy hxy

/-- The derivative of `ψ_c` is nondecreasing. -/
theorem psiSlope_monotoneOn {c : ℝ} (hc : 0 ≤ c) : MonotoneOn (psiSlope c) (Set.Ioi 0) := by
  have key : ∀ k : ℕ, ∀ x y : ℝ, 0 < x → x ≤ y → maxDepth c x ≤ maxDepth c y + k →
      psiSlope c x ≤ psiSlope c y := by
    intro k
    induction k with
    | zero =>
      intro x y hx hxy h
      have hy := hx.trans_le hxy
      have h1 : maxDepth c x = maxDepth c y := le_antisymm h (maxDepth_antitone hc hx hxy)
      obtain ⟨f1, f2⟩ := base_facts (maxDepth_spec c y hc hy).2.1
      rw [psiSlope, psiSlope, h1]
      exact psiPieceSlope_monotoneOn f1 f2 hx hy hxy
    | succ k ih =>
      intro x y hx hxy h
      by_cases h' : maxDepth c x ≤ maxDepth c y + k
      · exact ih x y hx hxy h'
      have hy := hx.trans_le hxy
      have hyb := (maxDepth_spec c y hc hy).2.1
      obtain ⟨j, hj⟩ : ∃ j, maxDepth c x = j + 1 := ⟨maxDepth c y + k, by omega⟩
      have hjb : baseDepth c + 1 ≤ j + 1 := by omega
      have hSx : logRatio c (j + 1) x ≤ 0 := (le_maxDepth_iff hc hx (by omega)).1 hj.ge
      have hSy : 0 < logRatio c (j + 1) y := by
        by_contra hcon
        have := (le_maxDepth_iff hc hy (show baseDepth c ≤ j + 1 by omega)).2 (not_lt.1 hcon)
        omega
      have hcont : ContinuousOn (logRatio c (j + 1)) (Set.Icc x y) := fun b hb =>
        (continuousAt_logRatio (by omega) (hx.trans_le hb.1)).continuousWithinAt
      obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc hxy hcont ⟨hSx, hSy.le⟩
      have hb' : 0 < b := hx.trans_le hb.1
      have hby : b < y := lt_of_le_of_ne hb.2 (by rintro rfl; linarith)
      obtain ⟨f1, f2⟩ := base_facts (show baseDepth c ≤ j + 1 by omega)
      have hMb : maxDepth c b = j + 1 := maxDepth_eq hc hb' (by omega) hb0.le
        (logRatio_succ_pos f1 f2 hb' hb0.ge)
      have step1 : psiSlope c x ≤ psiSlope c b := by
        rw [psiSlope, psiSlope, hj, hMb]
        exact psiPieceSlope_monotoneOn f1 f2 hx hb' hb.1
      refine step1.trans ?_
      have hlim : Tendsto (psiSlope c) (𝓝[>] b) (𝓝 (psiSlope c b)) :=
        (continuousAt_psiSlope hc hb').tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hby] with z hz
      have hz0 := hb'.trans hz.1
      refine ih z y hz0 hz.2.le ?_
      have : ¬ j + 1 ≤ maxDepth c z := fun hcon => by
        have h1 := (le_maxDepth_iff hc hz0 (show baseDepth c ≤ j + 1 by omega)).1 hcon
        have h2 := logRatio_strictMonoOn (one_lt_sub hjb) f2 hb' hz0 hz.1
        linarith
      omega
  intro x hx y _ hxy
  exact key (maxDepth c x) x y hx hxy (by omega)

/-- The function `ψ_c` is convex on `(0, ∞)`. -/
theorem psi_convexOn {c : ℝ} (hc : 0 ≤ c) : ConvexOn ℝ (Set.Ioi 0) (psi c) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun β hβ => (hasDerivAt_psi hc hβ).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun β hβ => (hasDerivAt_psi hc hβ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    exact (psiSlope_monotoneOn hc).congr fun β hβ => (hasDerivAt_psi hc hβ).deriv.symm

/-- The function `ψ_c` lies above its tangents. -/
theorem psi_tangent {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) :
    psi c x + psiSlope c x * (y - x) ≤ psi c y := by
  have hconv := psi_convexOn hc
  rcases lt_trichotomy x y with h | rfl | h
  · have := hconv.le_slope_of_hasDerivAt hx hy h (hasDerivAt_psi hc hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hconv.slope_le_of_hasDerivAt hy hx h (hasDerivAt_psi hc hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-! ### Behaviour at infinity -/

/-- For large `β` the integer `M_c(β)` is `m`. -/
theorem eventually_maxDepth_eq_base {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ β in atTop, maxDepth c β = baseDepth c := by
  have h1 := one_lt_sub (c := c) (j := baseDepth c + 1) le_rfl
  obtain ⟨y, hy, hy1⟩ := exists_logRatio_nonneg h1 (Nat.succ_pos _)
  filter_upwards [eventually_gt_atTop y] with β hβ
  have hβ0 := hy.trans hβ
  exact maxDepth_eq hc hβ0 le_rfl (logRatio_base_nonpos hc hβ0)
    (hy1.trans_lt (logRatio_strictMonoOn h1 (Nat.succ_pos _) hy hβ0 hβ))

/-- Expansion of `log sinh` at infinity. -/
theorem tendsto_log_sinh {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β : ℝ => Real.log (Real.sinh (β * a)) - β * a) atTop (𝓝 (-Real.log 2)) := by
  have h0 : Tendsto (fun β : ℝ => β * a) atTop atTop := tendsto_id.atTop_mul_const ha
  have h1 : Tendsto (fun β : ℝ => (1 - Real.exp (-(β * a)) ^ 2) / 2) atTop (𝓝 ((1 - 0 ^ 2) / 2)) :=
    (((Real.tendsto_exp_neg_atTop_nhds_zero.comp h0).pow 2).const_sub 1).div_const 2
  have h2 := h1.log (by norm_num)
  have e : Real.log ((1 - 0 ^ 2) / 2) = -Real.log 2 := by
    rw [← Real.log_inv]; norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hs : 0 < Real.sinh (β * a) := Real.sinh_pos_iff.2 (by positivity)
  have key : (1 - Real.exp (-(β * a)) ^ 2) / 2 * Real.exp (β * a) = Real.sinh (β * a) := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
  have hne : (1 - Real.exp (-(β * a)) ^ 2) / 2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at key
    linarith
  rw [eq_sub_iff_add_eq, ← key, Real.log_mul hne (Real.exp_pos _).ne', Real.log_exp]

/-- Expansion of `S_j` at infinity. -/
theorem tendsto_logRatio {c : ℝ} {j : ℕ} (hj : 2 * c < j) (hj0 : 0 < j) :
    Tendsto (fun β : ℝ => logRatio c j β - β * ((j : ℝ) - 2 * c - 1)) atTop
      (𝓝 (-Real.log j)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have h1 := tendsto_log_sinh (a := (j : ℝ) - 2 * c) (by linarith)
  have h2 := tendsto_log_sinh (a := 1) one_pos
  have h3 := (h1.sub h2).sub_const (Real.log j)
  rw [sub_self, zero_sub] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.2 hβ
  have hs2 : 0 < Real.sinh (β * ((j : ℝ) - 2 * c)) :=
    Real.sinh_pos_iff.2 (mul_pos hβ (by linarith))
  rw [logRatio, Real.log_div hs2.ne' (by positivity), Real.log_mul hj'.ne' hs.ne', mul_one]
  ring

/-- The threshold in terms of `m`. -/
theorem threshold_mul_log (c : ℝ) :
    threshold c * Real.log 2 = Real.log ((baseDepth c : ℝ) + 1) / (baseDepth c : ℝ) -
      Real.log (baseDepth c : ℝ) / ((baseDepth c : ℝ) + 1) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hm : (0 : ℝ) < baseDepth c := by exact_mod_cast baseDepth_pos c
  set m : ℝ := (baseDepth c : ℝ)
  have e0 : 1 - 1 / (m + 1) = m / (m + 1) := by field_simp; ring
  have ht : threshold c = Real.binEntropy (1 / (m + 1)) / Real.log 2 / m := rfl
  rw [ht, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, e0]
  simp only [Real.negMulLog]
  rw [Real.log_div one_ne_zero (by positivity), Real.log_div hm.ne' (by positivity), Real.log_one]
  field_simp
  ring

/-- Equation (8.2) of the written proof, without a rate. -/
theorem tendsto_psi_sub {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun β : ℝ => psi c β - hindsightLevel c * β + threshold c * Real.log 2) atTop
      (𝓝 0) := by
  obtain ⟨f1, f2⟩ := base_facts (c := c) le_rfl
  have hm : (0 : ℝ) < baseDepth c := by exact_mod_cast f2
  have h1 := (tendsto_logRatio (c := c) (j := baseDepth c + 1) (by push_cast; linarith)
    (Nat.succ_pos _)).div_const (baseDepth c : ℝ)
  have h2 := (tendsto_logRatio f1 f2).div_const ((baseDepth c : ℝ) + 1)
  have h3 := (h1.sub h2).add_const (threshold c * Real.log 2)
  have e : -Real.log ((baseDepth c + 1 : ℕ) : ℝ) / (baseDepth c : ℝ) -
      -Real.log (baseDepth c : ℝ) / ((baseDepth c : ℝ) + 1) + threshold c * Real.log 2 = 0 := by
    rw [threshold_mul_log]
    push_cast
    ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_maxDepth_eq_base hc] with β hβ
  rw [psi_eq_piece, hβ, psiPiece, hindsightLevel]
  push_cast
  field_simp
  ring

end CausalTradingFairSubmarkets
