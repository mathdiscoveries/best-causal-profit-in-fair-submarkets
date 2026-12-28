/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CausalTradingFairSubmarkets.Value
public import CausalTradingFairSubmarkets.Hindsight
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The gap to hindsight

This file proves `hindsight_gap` and `least_dependence`. For a family `K` of nonempty sets
that covers all stocks, the gap of a `K`-fair law and a trader is the mean hindsight profit, which is
the same for all `K`-fair laws, minus the expected profit of the trader. For the least dependence,
the law and the trader at horizon `T` have an error within `1 / (T + 1)` of the infimum of one error
functional. This replaces the choice of parameters by stages in the written proof.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace CausalTradingFairSubmarkets

/-- The mean total hindsight profit under a law with uniform rows. -/
noncomputable def meanHindsight {n : ℕ} (c : Fin n → ℝ) (T : ℕ) : ℝ := ∑ i, meanBest (c i) T

theorem tendsto_meanHindsight {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Tendsto (fun T : ℕ => meanHindsight c T / T) atTop (𝓝 (∑ i, hindsightLevel (c i))) := by
  simp only [meanHindsight, Finset.sum_div]
  exact tendsto_finsetSum _ fun i _ => tendsto_meanBest (hc i)

theorem regret_eq {n T : ℕ} (c : Fin n → ℝ) {K : Finset (Finset (Fin n))} (hK : IsCover K)
    {P : PMF (Path n T)} (hP : IsFair K P) (h : Path n T → Fin n → Fin T → ℝ) :
    regret c P h = meanHindsight c T - expect P (fun x => profit c (h x) x) := by
  rw [regret, expect_sub P (maxProfit c) (fun x => profit c (h x) x),
    expect_maxProfit c (rowsUniform_of_isFair hK hP)]
  rfl

theorem optimum_le_level {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) : optimum c K ≤ ∑ i, hindsightLevel (c i) := by
  obtain ⟨R, h1, -, h⟩ := (optimum_isGreatest hc K).1
  rw [h]
  exact Finset.sum_le_sum fun i _ => curve_le_level (hc i) (h1 i).1

/-- The criterion for a zero gap in Section 10 of the written proof. -/
theorem gap_eq_zero_iff {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) :
    ∑ i, hindsightLevel (c i) - optimum c K = 0 ↔
      ∑ i, threshold (c i) ≤ (n : ℝ) - maxSize K := by
  constructor
  · intro h
    obtain ⟨R, h1, h2, h3⟩ := (optimum_isGreatest hc K).1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h2
    by_contra! hlt
    have h4 : ∑ j, curve (c j) (R j) < ∑ j, hindsightLevel (c j) :=
      Finset.sum_lt_sum (fun j _ => curve_le_level (hc j) (h1 j).1)
        ⟨i, Finset.mem_univ i, curve_lt_level (hc i) (h1 i).1 hlt⟩
    linarith
  · intro h
    have h1 : ∑ i, hindsightLevel (c i) ≤ optimum c K :=
      (optimum_isGreatest hc K).2 ⟨fun i => threshold (c i),
        fun i => ⟨(threshold_mem (c i)).1.le, (threshold_mem (c i)).2⟩, h,
        Finset.sum_congr rfl fun i _ => (curve_eq_level (hc i) le_rfl).symm⟩
    linarith [optimum_le_level hc K]

/-- The infimum of the gap at one horizon. -/
theorem sInf_regret {n T : ℕ} (hT : 1 ≤ T) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K : Finset (Finset (Fin n))} (hK : IsCover K) :
    sInf {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧ v = regret c P h / T} =
        (meanHindsight c T - value c K T) / T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine IsGLB.csInf_eq ⟨?_, ?_⟩
    ⟨_, uniformOn (Path n T), _, isFair_uniformOn K, isTrader_zero, rfl⟩
  · rintro _ ⟨P, h, hP, hh, rfl⟩
    rw [regret_eq c hK hP]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (le_value hc hP hh) _) hT0.le
  · intro b hb
    rw [le_div_iff₀ hT0]
    have h1 : value c K T ≤ meanHindsight c T - b * T := by
      refine csSup_le ⟨0, valueSet_nonempty c K T⟩ ?_
      rintro _ ⟨P, h, hP, hh, rfl⟩
      have h2 := hb ⟨P, h, hP, hh, rfl⟩
      rw [regret_eq c hK hP, le_div_iff₀ hT0] at h2
      linarith
    linarith

/-- **Part D, gap to hindsight.** Let the costs be nonnegative and let `K` be a family of nonempty
sets that covers all stocks. The infimum of `G_T / T` over all `K`-fair laws and all traders tends
to `∑ i, w_{c i} - V*`. This limit is nonnegative, and it is `0` if and only if `∑ i, r_{c i} ≤ n -
κ`, where `κ` is the size of the largest member of `K`. -/
theorem hindsight_gap {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K) :
    Tendsto (fun T : ℕ => sInf {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
        IsFair K P ∧ IsTrader h ∧ v = regret c P h / T}) atTop
        (𝓝 (∑ i, hindsightLevel (c i) - optimum c K)) ∧
      0 ≤ ∑ i, hindsightLevel (c i) - optimum c K ∧
      (∑ i, hindsightLevel (c i) - optimum c K = 0 ↔
        ∑ i, threshold (c i) ≤ (n : ℝ) - maxSize K) := by
  refine ⟨?_, sub_nonneg.2 (optimum_le_level hc K), gap_eq_zero_iff hc K⟩
  refine ((tendsto_meanHindsight hc).sub (value_limit c hc K hK).2.2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [sInf_regret hT hc hK, sub_div]

/-- Laws and traders that are nearly optimal in profit and in dependence. -/
theorem exists_near_optimal {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K : Finset (Finset (Fin n))} (hK : IsCover K)
    (hr : ∑ i, threshold (c i) ≤ (n : ℝ) - maxSize K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
      IsFair K P ∧ IsTrader h ∧
        T * (∑ i, hindsightLevel (c i) - ε) ≤ expect P (fun x => profit c (h x) x) ∧
          deficit P ≤ T * (∑ i, threshold (c i) + ε) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Eventually.of_forall fun T =>
      ⟨uniformOn _, _, isFair_uniformOn K, isTrader_zero, ?_, ?_⟩
    · simp only [profit_zero, expect_const, Finset.univ_eq_empty, Finset.sum_empty, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg T) (by linarith)
    · refine (deficit_le _).trans ?_
      simp only [Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  · have hpos : 0 < ∑ i, threshold (c i) :=
      Finset.sum_pos (fun i _ => (threshold_mem (c i)).1) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hκ : maxSize K < n := by
      have : (maxSize K : ℝ) < n := by linarith
      exact_mod_cast this
    have hB : (1 : ℝ) ≤ (n : ℝ) - maxSize K := by
      have : (maxSize K : ℝ) + 1 ≤ n := by exact_mod_cast hκ
      linarith
    obtain ⟨R, r1, r2, r3⟩ := exists_interior hc (fun i => (threshold_mem (c i)).1.le) hB hr
      (show 0 < ε / 2 by positivity)
    have hw : ∑ i, curve (c i) (threshold (c i)) = ∑ i, hindsightLevel (c i) :=
      Finset.sum_congr rfl fun i _ => curve_eq_level (hc i) le_rfl
    have hRr : ∑ i, R i ≤ ∑ i, threshold (c i) := Finset.sum_le_sum fun i _ => (r1 i).2.le
    filter_upwards [exists_good_market hK hc r1 r2 (show 0 < ε / 2 by positivity)] with T hT
    obtain ⟨P, h, hP, hh, h1, h2⟩ := hT
    refine ⟨P, h, hP, hh, le_trans ?_ h1, h2.trans ?_⟩ <;>
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T) <;> linarith

/-- The lower bound for the dependence in Section 10 of the written proof. -/
theorem deficit_ge_of_regret {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {K : Finset (Finset (Fin n))} (hK : IsCover K) {P : ∀ T : ℕ, PMF (Path n T)}
    {h : ∀ T : ℕ, Path n T → Fin n → Fin T → ℝ} (hP : ∀ T, IsFair K (P T))
    (hh : ∀ T, IsTrader (h T))
    (ho : (fun T : ℕ => regret c (P T) (h T)) =o[atTop] (fun T : ℕ => (T : ℝ))) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∑ i, threshold (c i) - δ ≤ deficit (P T) / T := by
  set δ' : ℝ := δ / (n + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hnδ : n * δ' ≤ δ := by
    rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- a uniform loss for rates more than `δ'` below the thresholds
  have hloss : ∀ i, ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 ≤ R → R < threshold (c i) - δ' →
      curve (c i) R ≤ hindsightLevel (c i) - η := by
    intro i
    by_cases h0 : 0 ≤ threshold (c i) - δ'
    · refine ⟨hindsightLevel (c i) - curve (c i) (threshold (c i) - δ'),
        sub_pos.2 (curve_lt_level (hc i) h0 (by linarith)), fun R hR hlt => ?_⟩
      have := curve_mono (hc i) (Set.mem_Ici.2 hR) (Set.mem_Ici.2 h0) hlt.le
      linarith
    · exact ⟨1, one_pos, fun R hR hlt => absurd (hR.trans_lt hlt).le h0⟩
  choose η hη0 hη using hloss
  obtain ⟨η₀, hη₀, hη₀0⟩ : ∃ η₀ : ℝ, (∀ i, η₀ ≤ η i) ∧ 0 < η₀ := by
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i, x ≤ η i := eventually_all.2 fun i => by
      filter_upwards [Ioc_mem_nhdsGT (hη0 i)] with x hx using hx.2
    exact (h1.and self_mem_nhdsWithin).exists
  have hA := (tendsto_meanHindsight hc).eventually
    (lt_mem_nhds (show ∑ i, hindsightLevel (c i) - η₀ / 4 < ∑ i, hindsightLevel (c i) by linarith))
  filter_upwards [hA, ho.def (show 0 < η₀ / 4 by positivity), eventually_ge_atTop 1] with T h1 h2 hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  rw [lt_div_iff₀ hT0] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT0, regret_eq c hK (hP T)] at h2
  have h3 := (abs_le.1 h2).2
  obtain ⟨R, r1, r2, r3⟩ := profit_bound hT c hc (P T) (rowsUniform_of_isFair hK (hP T)) (h T) (hh T)
  have h4 : expect (P T) (fun x => profit c (h T x) x) ≤ T * ∑ i, curve (c i) (R i) := by
    unfold profit
    rw [expect_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => r3 i
  have h5 : ∑ i, hindsightLevel (c i) - η₀ / 2 < ∑ i, curve (c i) (R i) := by
    refine lt_of_mul_lt_mul_left ?_ hT0.le
    linarith
  have h6 : ∀ i, threshold (c i) - δ' ≤ R i := by
    intro i
    by_contra! hlt
    have h7 := hη i (R i) (r1 i).1 hlt
    have h8 : ∑ j, (hindsightLevel (c j) - curve (c j) (R j)) < η₀ / 2 := by
      rw [Finset.sum_sub_distrib]; linarith
    have h9 := Finset.single_le_sum (f := fun j => hindsightLevel (c j) - curve (c j) (R j))
      (fun j _ => sub_nonneg.2 (curve_le_level (hc j) (r1 j).1)) (Finset.mem_univ i)
    linarith [hη₀ i]
  refine le_trans ?_ r2
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h6 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h7
  linarith

/-- **Part D, least dependence.** Let the costs be nonnegative, let `K` be a family of nonempty sets
that covers all stocks, and let the limiting gap `∑ i, w_{c i} - V*` be `0`. Consider all sequences,
indexed by the horizon `T`, of `K`-fair laws and traders with `G_T = o(T)`. The smallest value of
`limsup_T D_T / T`, where `D_T` is the entropy deficit of the law, is `∑ i, r_{c i}`, and it is
attained. -/
theorem least_dependence {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K)
    (hgap : ∑ i, hindsightLevel (c i) - optimum c K = 0) :
    IsLeast {L : ℝ | ∃ (P : ∀ T : ℕ, PMF (Path n T)) (h : ∀ T : ℕ, Path n T → Fin n → Fin T → ℝ),
        (∀ T, IsFair K (P T)) ∧ (∀ T, IsTrader (h T)) ∧
        (fun T : ℕ => regret c (P T) (h T)) =o[atTop] (fun T : ℕ => (T : ℝ)) ∧
        L = limsup (fun T : ℕ => deficit (P T) / T) atTop}
      (∑ i, threshold (c i)) := by
  have hr := (gap_eq_zero_iff hc K).1 hgap
  set w : ℝ := ∑ i, hindsightLevel (c i) with hw
  set r : ℝ := ∑ i, threshold (c i) with hrd
  constructor
  · -- the error of a law and a trader
    let err : ∀ T : ℕ, PMF (Path n T) × (Path n T → Fin n → Fin T → ℝ) → ℝ := fun T q =>
      max (w - expect q.1 (fun x => profit c (q.2 x) x) / T) (deficit q.1 / T - r)
    let adm : ∀ T : ℕ, Set (PMF (Path n T) × (Path n T → Fin n → Fin T → ℝ)) := fun T =>
      {q | IsFair K q.1 ∧ IsTrader q.2}
    have hbdd : ∀ T, BddBelow (err T '' adm T) := fun T => ⟨-r, by
      rintro _ ⟨q, -, rfl⟩
      refine le_trans ?_ (le_max_right _ _)
      have := div_nonneg (deficit_nonneg q.1) (Nat.cast_nonneg (α := ℝ) T)
      linarith⟩
    have hne : ∀ T, (err T '' adm T).Nonempty := fun T =>
      ⟨_, (uniformOn _, _), ⟨isFair_uniformOn K, isTrader_zero⟩, rfl⟩
    have hsel : ∀ T : ℕ, ∃ q ∈ adm T, err T q < sInf (err T '' adm T) + 1 / ((T : ℝ) + 1) := by
      intro T
      obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne T)
        (lt_add_of_pos_right (sInf (err T '' adm T)) (show 0 < 1 / ((T : ℝ) + 1) by positivity))
      exact ⟨q, hq, h⟩
    choose q hq hqe using hsel
    have herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, err T (q T) ≤ ε := by
      intro ε hε
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [exists_near_optimal hc hK hr (show 0 < ε / 2 by positivity),
        h1.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)), eventually_ge_atTop 1]
        with T hT h2 hT1
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
      obtain ⟨P, h, hP, hh, h3, h4⟩ := hT
      have h5 : err T (P, h) ≤ ε / 2 := by
        refine max_le ?_ ?_
        · rw [sub_le_comm, le_div_iff₀ hT0]; linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hT0]; linarith
      have h6 := csInf_le (hbdd T) ⟨(P, h), ⟨hP, hh⟩, rfl⟩
      have h7 := hqe T
      linarith
    have ho : (fun T : ℕ => regret c (q T).1 (q T).2) =o[atTop] (fun T : ℕ => (T : ℝ)) := by
      refine isLittleO_iff.2 fun ε hε => ?_
      filter_upwards [herr (ε / 2) (by positivity), (tendsto_meanHindsight hc).eventually
        (gt_mem_nhds (show w < w + ε / 2 by linarith)), eventually_ge_atTop 1] with T h1 h2 hT1
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT0,
        abs_of_nonneg (regret_nonneg hc _ (hq T).2), regret_eq c hK (hq T).1]
      have h3 := (le_max_left _ _).trans h1
      rw [sub_le_comm, le_div_iff₀ hT0] at h3
      rw [div_lt_iff₀ hT0] at h2
      linarith
    refine ⟨fun T => (q T).1, fun T => (q T).2, fun T => (hq T).1, fun T => (hq T).2, ho, ?_⟩
    refine (Tendsto.limsup_eq ?_).symm
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [deficit_ge_of_regret hc hK (fun T => (hq T).1) (fun T => (hq T).2) ho
        (show 0 < (r - a) / 2 by linarith)] with T hT
      linarith
    · intro a ha
      filter_upwards [herr ((a - r) / 2) (by linarith)] with T hT
      have := (le_max_right _ _).trans hT
      linarith
  · rintro _ ⟨P, h, hP, hh, ho, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := deficit_ge_of_regret hc hK hP hh ho hδ
    have h2 : r - δ ≤ limsup (fun T : ℕ => deficit (P T) / T) atTop := by
      refine le_limsup_of_frequently_le h1.frequently ⟨n, ?_⟩
      rw [eventually_map]
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
      rw [div_le_iff₀ hT0]
      exact deficit_le (P T)
    linarith

end CausalTradingFairSubmarkets
