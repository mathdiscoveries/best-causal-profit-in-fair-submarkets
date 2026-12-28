/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Pieces
public import CausalTradingFairSubmarkets.Small
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shape of the curve `W_c`

This file proves Part C1 (`curve_shape`) and Part C2 (`curve_parametric`), as in
Section 8 of the written proof. Throughout `c ≥ 0`, and the curve is considered for `R ≥ 0`. There
it is an infimum of increasing affine functions of `R`, so it is concave and nondecreasing. For
`β > 0` the function `ψ_c(β) - w_c β + r_c log 2` is nonnegative, and it tends to `0` as `β → ∞`,
which gives the plateau.
-/

@[expose] public section

open Filter Topology

namespace CausalTradingFairSubmarkets

theorem curve_le {c R β : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hβ : 0 < β) :
    curve c R ≤ (R * Real.log 2 + psi c β) / β :=
  csInf_le (curve_bddBelow c R hc hR) ⟨β, hβ, rfl⟩

theorem le_curve {c R a : ℝ} (h : ∀ β : ℝ, 0 < β → a ≤ (R * Real.log 2 + psi c β) / β) :
    a ≤ curve c R := by
  refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨β, hβ, rfl⟩
  exact h β hβ

/-- The limit `ψ_c(0+) = 0`, needed to extend `ψ_c` to `0`. -/
theorem tendsto_psi_zero {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ => psi c (t ^ 3)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, t₀, hK, ht₀, -, h⟩ := psi_small hc
  have h1 : Tendsto (fun t : ℝ => (t ^ 3) ^ 2 / 2 + K * t ^ 8) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (t ^ 3) ^ 2 / 2 + K * t ^ 8 := by fun_prop
    have h2 := this.tendsto 0
    norm_num at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (psi_pos c _ hc (pow_pos ht 3)).le
  · filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    have := (abs_le.1 (h t ht.1 ht.2)).2
    linarith

/-- The tangent of `ψ_c` lies below `0` at the origin. -/
theorem psi_le_mul_slope {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) : psi c x ≤ x * psiSlope c x := by
  have h1 : Tendsto (fun t : ℝ => psi c x + psiSlope c x * (t ^ 3 - x)) (𝓝[>] 0)
      (𝓝 (psi c x + psiSlope c x * (0 - x))) := by
    have : Continuous fun t : ℝ => psi c x + psiSlope c x * (t ^ 3 - x) := by fun_prop
    have h2 := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 (tendsto_psi_zero hc) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact psi_tangent hc hx (pow_pos ht 3))
  linarith

theorem curve_zero {c : ℝ} (hc : 0 ≤ c) : curve c 0 = 0 := by
  refine le_antisymm ?_ (curve_nonneg c 0 hc le_rfl)
  obtain ⟨K, t₀, hK, ht₀, -, h⟩ := psi_small hc
  have h1 : Tendsto (fun t : ℝ => t ^ 3 / 2 + K * t ^ 5) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => t ^ 3 / 2 + K * t ^ 5 := by fun_prop
    have h2 := this.tendsto 0
    norm_num at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
  have ht3 : 0 < t ^ 3 := pow_pos ht.1 3
  refine (curve_le hc le_rfl ht3).trans ?_
  rw [div_le_iff₀ ht3]
  have := (abs_le.1 (h t ht.1 ht.2)).2
  nlinarith

theorem curve_concaveOn {c : ℝ} (hc : 0 ≤ c) : ConcaveOn ℝ (Set.Ici 0) (curve c) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => le_curve fun β hβ => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (curve_le hc hx hβ) ha
  have h2 := mul_le_mul_of_nonneg_left (curve_le hc hy hβ) hb
  have e : ((a • x + b • y) * Real.log 2 + psi c β) / β =
      a * ((x * Real.log 2 + psi c β) / β) + b * ((y * Real.log 2 + psi c β) / β) := by
    simp only [smul_eq_mul]
    field_simp
    linear_combination (-psi c β) * hab
  rw [e]
  exact add_le_add h1 h2

theorem curve_mono {c : ℝ} (hc : 0 ≤ c) : MonotoneOn (curve c) (Set.Ici 0) := by
  intro x hx y hy hxy
  refine le_curve fun β hβ => (curve_le hc hx hβ).trans ?_
  have := mul_le_mul_of_nonneg_right hxy (Real.log_pos one_lt_two).le
  exact div_le_div_of_nonneg_right (by linarith) hβ.le

/-- All slopes of `ψ_c` are at most the limiting slope `w_c`. -/
theorem psiSlope_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) : psiSlope c x ≤ hindsightLevel c := by
  by_contra! hlt
  have h1 := tendsto_psi_sub hc
  have h2 : Tendsto (fun y : ℝ => (psiSlope c x - hindsightLevel c) * y +
      (psi c x - psiSlope c x * x + threshold c * Real.log 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (sub_pos.2 hlt))
  have h3 := tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_gt_atTop 0] with y hy
    have := psi_tangent hc hx hy
    change _ ≤ psi c y - hindsightLevel c * y + threshold c * Real.log 2
    linarith) h2
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h1

/-- The remark `η ≥ 0` after equation (8.2) of the written proof. -/
theorem level_mul_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    hindsightLevel c * x ≤ threshold c * Real.log 2 + psi c x := by
  have h1 := le_of_tendsto (tendsto_psi_sub hc) (b := psi c x - hindsightLevel c * x +
      threshold c * Real.log 2) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    have h2 := psi_tangent hc (hx.trans_le hy) hx
    have h3 := psiSlope_le hc (hx.trans_le hy)
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hy)])
  linarith

theorem tendsto_quotient {c : ℝ} (hc : 0 ≤ c) (R : ℝ) :
    Tendsto (fun β : ℝ => (R * Real.log 2 + psi c β) / β) atTop (𝓝 (hindsightLevel c)) := by
  have h1 := ((tendsto_psi_sub hc).add_const ((R - threshold c) * Real.log 2)).div_atTop
    tendsto_id
  have h2 := h1.const_add (hindsightLevel c)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  simp only [id]
  field_simp
  ring

theorem curve_le_level {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) : curve c R ≤ hindsightLevel c :=
  ge_of_tendsto (tendsto_quotient hc R) (by
    filter_upwards [eventually_gt_atTop 0] with β hβ using curve_le hc hR hβ)

theorem threshold_mem (c : ℝ) : threshold c ∈ Set.Ioc (0 : ℝ) 1 := by
  have hm : (1 : ℝ) ≤ baseDepth c := by exact_mod_cast baseDepth_pos c
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 < Real.binEntropy (1 / ((baseDepth c : ℝ) + 1)) :=
    Real.binEntropy_pos (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  refine ⟨by unfold threshold; positivity, ?_⟩
  unfold threshold
  rw [div_div, div_le_one (by positivity)]
  exact Real.binEntropy_le_log_two.trans (le_mul_of_one_le_right hl.le hm)

theorem curve_eq_level {c R : ℝ} (hc : 0 ≤ c) (hR : threshold c ≤ R) :
    curve c R = hindsightLevel c := by
  refine le_antisymm (curve_le_level hc ((threshold_mem c).1.le.trans hR))
    (le_curve fun β hβ => ?_)
  rw [le_div_iff₀ hβ]
  have := mul_le_mul_of_nonneg_right hR (Real.log_pos one_lt_two).le
  linarith [level_mul_le hc hβ]

theorem curve_lt_level {c R : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ R) (hR : R < threshold c) :
    curve c R < hindsightLevel c := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨β, h1, hβ⟩ := (((tendsto_psi_sub hc).eventually
    (gt_mem_nhds (mul_pos (sub_pos.2 hR) hl))).and (eventually_gt_atTop 0)).exists
  refine (curve_le hc h0 hβ).trans_lt ?_
  rw [div_lt_iff₀ hβ]
  linarith

theorem curve_strictMonoOn {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (curve c) (Set.Icc 0 (threshold c)) := by
  intro x hx y hy hxy
  have hxr : x < threshold c := hxy.trans_le hy.2
  have hd : 0 < threshold c - x := sub_pos.2 hxr
  have ht : 0 < (y - x) / (threshold c - x) := div_pos (sub_pos.2 hxy) hd
  have ht1 : 0 ≤ 1 - (y - x) / (threshold c - x) :=
    sub_nonneg.2 ((div_le_one hd).2 (by linarith [hy.2]))
  have h1 := (curve_concaveOn hc).2 (Set.mem_Ici.2 hx.1)
    (Set.mem_Ici.2 (threshold_mem c).1.le) ht1 ht.le (by ring)
  have e : (1 - (y - x) / (threshold c - x)) • x +
      ((y - x) / (threshold c - x)) • threshold c = y := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e, curve_eq_level hc le_rfl] at h1
  simp only [smul_eq_mul] at h1
  have h2 := mul_lt_mul_of_pos_left (curve_lt_level hc hx.1 hxr) ht
  linarith

theorem curve_continuousOn {c : ℝ} (hc : 0 ≤ c) : ContinuousOn (curve c) (Set.Ici 0) := by
  intro R hR
  rcases (Set.mem_Ici.1 hR).eq_or_lt with rfl | hR0
  · rw [ContinuousWithinAt, curve_zero hc, tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ha.trans_le (curve_nonneg c x hc hx)
    · have h0 : curve c 0 < a := by rwa [curve_zero hc]
      obtain ⟨_, ⟨β, hβ, rfl⟩, h1⟩ :=
        exists_lt_of_csInf_lt ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) h0
      have hcont : Continuous fun x : ℝ => (x * Real.log 2 + psi c β) / β := by fun_prop
      have h2 := (hcont.tendsto 0).eventually (gt_mem_nhds h1)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with x hx h3
      exact (curve_le hc hx hβ).trans_lt h3
  · have h1 := (curve_concaveOn hc).continuousOn_interior
    rw [interior_Ici] at h1
    exact (h1.continuousAt (Ioi_mem_nhds hR0)).continuousWithinAt

/-- **Part C1.** For `c ≥ 0` the function `ψ_c` is convex and continuously differentiable on
`(0, ∞)`. The threshold satisfies `0 < r_c ≤ 1`. The curve `W_c` is concave and continuous on
`[0, 1]`, vanishes at `0`, is strictly increasing on `[0, r_c]` and equals `w_c` on `[r_c, 1]`. -/
theorem curve_shape (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi 0) (psi c) ∧ ContDiffOn ℝ 1 (psi c) (Set.Ioi 0) ∧
      threshold c ∈ Set.Ioc (0 : ℝ) 1 ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (curve c) ∧ ContinuousOn (curve c) (Set.Icc 0 1) ∧
      curve c 0 = 0 ∧ StrictMonoOn (curve c) (Set.Icc 0 (threshold c)) ∧
      ∀ R ∈ Set.Icc (threshold c) 1, curve c R = hindsightLevel c := by
  refine ⟨psi_convexOn hc, ?_, threshold_mem c,
    (curve_concaveOn hc).subset Set.Icc_subset_Ici_self (convex_Icc 0 1),
    (curve_continuousOn hc).mono Set.Icc_subset_Ici_self, curve_zero hc, curve_strictMonoOn hc,
    fun R hR => curve_eq_level hc hR.1⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num]
  refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2
    ⟨fun x hx => (hasDerivAt_psi hc hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.2 ?_⟩
  intro x hx
  refine ContinuousWithinAt.congr (continuousAt_psiSlope hc hx).continuousWithinAt
    (fun y hy => (hasDerivAt_psi hc hy).deriv) (hasDerivAt_psi hc hx).deriv

/-- **Part C2.** For `c ≥ 0` and `0 < R < r_c` some `β > 0` satisfies
`R log 2 = β ψ_c'(β) - ψ_c(β)`, and `W_c(R) = ψ_c'(β)` for every such `β`. -/
theorem curve_parametric (c : ℝ) (hc : 0 ≤ c) (R : ℝ) (hR : R ∈ Set.Ioo 0 (threshold c)) :
    (∃ β : ℝ, 0 < β ∧ R * Real.log 2 = β * deriv (psi c) β - psi c β) ∧
      ∀ β : ℝ, 0 < β → R * Real.log 2 = β * deriv (psi c) β - psi c β →
        curve c R = deriv (psi c) β := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRl : 0 < R * Real.log 2 := mul_pos hR.1 hl
  constructor
  · have hcont : ContinuousOn (fun β => β * psiSlope c β - psi c β) (Set.Ioi 0) := fun β hβ =>
      ((continuousAt_id.mul (continuousAt_psiSlope hc hβ)).sub
        (hasDerivAt_psi hc hβ).continuousAt).continuousWithinAt
    -- a point where the left side is at least the right side
    obtain ⟨a, ha, ha1⟩ : ∃ a : ℝ, 0 < a ∧ a * psiSlope c a - psi c a ≤ R * Real.log 2 := by
      obtain ⟨t, h1, ht⟩ := (((tendsto_psi_zero hc).eventually (gt_mem_nhds hRl)).and
        self_mem_nhdsWithin).exists
      have ht3 : 0 < t ^ 3 := pow_pos ht 3
      refine ⟨t ^ 3 / 2, by positivity, ?_⟩
      have h2 := psi_tangent hc (show 0 < t ^ 3 / 2 by positivity) ht3
      have h3 := psi_pos c (t ^ 3 / 2) hc (by positivity)
      linarith
    -- a point where the right side is at least the left side
    obtain ⟨b, hb, hb1⟩ : ∃ b : ℝ, 0 < b ∧ R * Real.log 2 ≤ b * psiSlope c b - psi c b := by
      by_contra! hcon
      have h0 := curve_lt_level hc hR.1.le hR.2
      obtain ⟨_, ⟨d, hd, rfl⟩, h1⟩ :=
        exists_lt_of_csInf_lt ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) h0
      refine absurd h1 (not_lt.2 (le_of_tendsto (tendsto_quotient hc R) ?_))
      filter_upwards [eventually_ge_atTop d] with y hy
      have hd0 : 0 < d := hd
      have hy0 : 0 < y := hd0.trans_le hy
      have h2 := psi_tangent hc hy0 hd0
      have h3 := hcon y hy0
      have h4 : psiSlope c y ≤ (R * Real.log 2 + psi c y) / y := by
        rw [le_div_iff₀ hy0]; linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hy)
      change _ ≤ (R * Real.log 2 + psi c d) / d
      rw [le_div_iff₀ hd0]
      have h6 : (R * Real.log 2 + psi c y) / y * y = R * Real.log 2 + psi c y := by field_simp
      linarith
    obtain ⟨β, hβ, h⟩ := isPreconnected_Ioi.intermediate_value (Set.mem_Ioi.2 ha)
      (Set.mem_Ioi.2 hb) hcont ⟨ha1, hb1⟩
    exact ⟨β, hβ, by rw [(hasDerivAt_psi hc hβ).deriv]; exact h.symm⟩
  · intro β hβ h
    rw [(hasDerivAt_psi hc hβ).deriv] at h ⊢
    refine le_antisymm ((curve_le hc hR.1.le hβ).trans_eq ?_) (le_curve fun y hy => ?_)
    · rw [h]; field_simp; ring
    · rw [le_div_iff₀ hy]
      linarith [psi_tangent hc hβ hy]

end CausalTradingFairSubmarkets
