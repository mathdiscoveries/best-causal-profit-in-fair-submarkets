/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering and equal bins

Two finite counting arguments replace the rate-distortion theorem that the written proof cites.
`exists_cover` chooses strategies one after the other so that a set of paths is covered up to a
small remainder. `exists_equal_bins` cuts a finite set into bins of equal size that respect a given
labelling up to few errors.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- The greedy choice of a codebook, one strategy after the other. It replaces the random codebook
behind the rate-distortion theorem in Section 7 of the written proof. -/
theorem exists_cover {X I : Type} [DecidableEq X] [Fintype I] (m : I → ℝ)
    (hm0 : ∀ w, 0 ≤ m w) (hm1 : ∑ w, m w = 1) (good : I → X → Prop)
    [∀ w x, Decidable (good w x)] (E : Finset X) {p : ℝ} (hp1 : p ≤ 1)
    (hE : ∀ x ∈ E, p ≤ ∑ w, m w * (if good w x then 1 else 0)) (N : ℕ) :
    ∃ j : Fin N → I, ((E.filter fun x => ∀ i, ¬ good (j i) x).card : ℝ) ≤
      (1 - p) ^ N * E.card := by
  induction N with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ := ih
    set F := E.filter fun x => ∀ i, ¬ good (j i) x with hF
    have h1 : p * F.card ≤ ∑ w, m w * ((F.filter fun x => good w x).card : ℝ) := by
      have h2 : ∑ x ∈ F, p ≤ ∑ x ∈ F, ∑ w, m w * (if good w x then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x hx => hE x (Finset.mem_filter.1 hx).1
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at h2
      rw [mul_comm]
      refine h2.trans_eq (Finset.sum_congr rfl fun w _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_boole]
    obtain ⟨w, hw⟩ : ∃ w, p * F.card ≤ ((F.filter fun x => good w x).card : ℝ) := by
      by_contra! hcon
      have hne : ∃ w, 0 < m w := by
        by_contra! h0
        have : ∑ w, m w ≤ 0 := Finset.sum_nonpos fun w _ => h0 w
        linarith
      obtain ⟨w₀, hw₀⟩ := hne
      have h2 : ∑ w, m w * ((F.filter fun x => good w x).card : ℝ) < ∑ w, m w * (p * F.card) :=
        Finset.sum_lt_sum (fun w _ => mul_le_mul_of_nonneg_left (hcon w).le (hm0 w))
          ⟨w₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon w₀) hw₀⟩
      rw [← Finset.sum_mul, hm1, one_mul] at h2
      linarith
    refine ⟨Fin.cons w j, ?_⟩
    have h3 : (E.filter fun x => ∀ i, ¬ good ((Fin.cons w j : Fin (N + 1) → I) i) x) =
        F.filter fun x => ¬ good w x := by
      ext x
      simp only [hF, Finset.mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    have h4 : ((F.filter fun x => good w x).card : ℝ) + ((F.filter fun x => ¬ good w x).card : ℝ) =
        F.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (fun x => good w x)
    rw [h3, pow_succ]
    have h5 := mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hp1)
    linarith

/-- The induction for `exists_equal_bins`, for a subset `s`. -/
theorem exists_bins {X I : Type} [DecidableEq X] [Fintype I] [DecidableEq I] [Nonempty I]
    (f : X → I) (q : ℕ) (m : ℕ) (s : Finset X) (hs : s.card = m * q) :
    ∃ (g : X → ℕ) (j : ℕ → I), (∀ w < m, (s.filter fun x => g x = w).card = q) ∧
      (∀ x ∈ s, g x < m) ∧ (s.filter fun x => f x ≠ j (g x)).card ≤ Fintype.card I * q := by
  induction m generalizing s with
  | zero =>
    have h0 : s = ∅ := by rw [← Finset.card_eq_zero, hs, zero_mul]
    subst h0
    exact ⟨fun _ => 0, fun _ => Classical.arbitrary I, by simp, by simp, by simp⟩
  | succ m ih =>
    -- choose the next bin, inside a fibre of `f` if there are more than `card I` bins left
    obtain ⟨b, hbs, hbq, i₀, hb⟩ : ∃ b ⊆ s, b.card = q ∧ ∃ i₀ : I,
        Fintype.card I ≤ m → ∀ x ∈ b, f x = i₀ := by
      by_cases hm : Fintype.card I ≤ m
      · obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
          (s := s) (t := (Finset.univ : Finset I)) (f := f) (n := q)
          (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by
            rw [hs, Finset.card_univ]
            exact Nat.mul_le_mul_right q (hm.trans m.le_succ))
        obtain ⟨b, hb1, hb2⟩ := Finset.exists_subset_card_eq hi
        exact ⟨b, hb1.trans (Finset.filter_subset _ _), hb2, i, fun _ x hx =>
          (Finset.mem_filter.1 (hb1 hx)).2⟩
      · obtain ⟨b, hb1, hb2⟩ := Finset.exists_subset_card_eq
          (show q ≤ s.card by rw [hs]; exact Nat.le_mul_of_pos_left q m.succ_pos)
        exact ⟨b, hb1, hb2, Classical.arbitrary I, fun h => absurd h hm⟩
    have hcard : (s \ b).card = m * q := by
      rw [Finset.card_sdiff_of_subset hbs, hs, hbq, Nat.succ_mul, Nat.add_sub_cancel]
    obtain ⟨g, j, h1, h2, h3⟩ := ih (s \ b) hcard
    refine ⟨fun x => if x ∈ b then m else g x, fun w => if w = m then i₀ else j w, ?_, ?_, ?_⟩
    · intro w hw
      by_cases hwm : w = m
      · have : (s.filter fun x => (if x ∈ b then m else g x) = w) = b := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, h⟩
            by_contra hxb
            rw [ite_eq_right hxb] at h
            have := h2 x (Finset.mem_sdiff.2 ⟨hx, hxb⟩)
            omega
          · intro hx
            exact ⟨hbs hx, by simp [hx, hwm]⟩
        rw [this, hbq]
      · have : (s.filter fun x => (if x ∈ b then m else g x) = w) =
            (s \ b).filter fun x => g x = w := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          by_cases hxb : x ∈ b
          · simp [hxb, Ne.symm hwm]
          · simp [hxb]
        rw [this, h1 w (by omega)]
    · intro x hx
      by_cases hxb : x ∈ b
      · simp [hxb]
      · simp only [hxb, ite_false]
        exact (h2 x (Finset.mem_sdiff.2 ⟨hx, hxb⟩)).trans m.lt_succ_self
    · by_cases hm : Fintype.card I ≤ m
      · refine le_trans (Finset.card_le_card ?_) h3
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
        by_cases hxb : x ∈ b
        · exact absurd (by simp [hxb, hb hm x hxb]) hx.2
        · have h4 := h2 x (Finset.mem_sdiff.2 ⟨hx.1, hxb⟩)
          have h5 := hx.2
          simp only [hxb, ite_false, h4.ne] at h5
          exact ⟨⟨hx.1, hxb⟩, h5⟩
      · refine (Finset.card_filter_le _ _).trans ?_
        rw [hs]
        exact Nat.mul_le_mul_right q (by omega)

/-- The bins of Section 7 of the written proof. The exceptions come from the pooled leftovers. -/
theorem exists_equal_bins {X I W U : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype W] [DecidableEq W] [Fintype U] (f : X → I)
    (hcard : Fintype.card X = Fintype.card W * Fintype.card U) :
    ∃ (e : W × U ≃ X) (j : W → I),
      (Finset.univ.filter fun p : W × U => f (e p) ≠ j p.1).card ≤
        Fintype.card I * Fintype.card U := by
  obtain ⟨g, j, h1, h2, h3⟩ := exists_bins f (Fintype.card U) (Fintype.card W) Finset.univ
    (by rw [Finset.card_univ, hcard])
  let num : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G : X → W := fun x => num.symm ⟨g x, h2 x (Finset.mem_univ x)⟩
  have hG : ∀ x w, G x = w ↔ g x = num w := by
    intro x w
    simp only [G, Equiv.symm_apply_eq, Fin.ext_iff]
  have hfib : ∀ w, Nonempty (U ≃ {x // G x = w}) := by
    intro w
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, ← h1 (num w) (num w).2]
    congr 1
    ext x
    simp [hG]
  let φ : ∀ w, U ≃ {x // G x = w} := fun w => (hfib w).some
  let e : W × U ≃ X := (Equiv.sigmaEquivProd W U).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv G))
  have he : ∀ p : W × U, G (e p) = p.1 := fun p => (φ p.1 p.2).2
  refine ⟨e, fun w => j (num w), ?_⟩
  refine le_trans (le_of_eq ?_) h3
  refine Finset.card_bij (fun p _ => e p) ?_ (fun a _ b _ h => e.injective h) ?_
  · intro p hp
    have h4 := (hG _ _).1 (he p)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [h4]
  · intro x hx
    refine ⟨e.symm x, ?_, by simp⟩
    have h4 := (hG _ _).1 (he (e.symm x))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hx h4 ⊢
    rwa [← h4]

end CausalTradingFairSubmarkets
