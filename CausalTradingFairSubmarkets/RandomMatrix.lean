/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A matrix with full row rank for every set of the family

The matrix step of Section 7 of the written proof. The rows and columns come in `n` blocks, of
sizes `a i` and `b - a i`. Assume `a i ≤ b` for every `i`, and
`∑ i, a i + n + 1 + |S| b ≤ n b` for every set `S` of the family. Then `exists_matrix` finds one
matrix over the field with two elements such that, for every set `S` of the family, the rows of the blocks in `S` stay independent when only the
columns of the blocks outside `S` are kept. `exists_preimage` states this as solvability of linear
equations.
-/

@[expose] public section

namespace CausalTradingFairSubmarkets

/-- The row index: a block `i` and a position in it. -/
abbrev RowIdx {n : ℕ} (a : Fin n → ℕ) : Type := Σ i : Fin n, Fin (a i)

/-- The column index: a block `i` and a position in it. -/
abbrev ColIdx {n : ℕ} (b : ℕ) (a : Fin n → ℕ) : Type := Σ i : Fin n, Fin (b - a i)

/-- The matrices in which a fixed combination of the rows vanishes on the columns in `J`. -/
def badMatrices {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (v : R → ZMod 2) (J : Finset C) : Finset (R → C → ZMod 2) :=
  Finset.univ.filter fun M => ∀ c ∈ J, ∑ r, v r * M r c = 0

/-- A nonzero combination vanishes on `J` for at most a fraction `2 ^ (-|J|)` of all matrices. -/
theorem card_badMatrices {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {v : R → ZMod 2} (hv : v ≠ 0) (J : Finset C) :
    (badMatrices v J).card * 2 ^ J.card ≤ Fintype.card (R → C → ZMod 2) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r, v r ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hv1 : v r₀ = 1 := by
    generalize v r₀ = z at *
    revert z
    decide
  let T : Finset (C → ZMod 2) := Fintype.piFinset fun c => if c ∈ J then Finset.univ else {0}
  have hT : T.card = 2 ^ J.card := by
    rw [Fintype.card_piFinset]
    have : ∀ c, (if c ∈ J then (Finset.univ : Finset (ZMod 2)) else {0}).card =
        if c ∈ J then 2 else 1 := fun c => by split_ifs <;> simp
    simp only [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hsum : ∀ (M : R → C → ZMod 2) (t : C → ZMod 2) (c : C),
      ∑ r, v r * (M r c + if r = r₀ then t c else 0) = ∑ r, v r * M r c + t c := by
    intro M t c
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    simp [hv1]
  rw [← hT, ← Finset.card_product, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun p r c => p.1 r c + if r = r₀ then p.2 c else 0) (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨M, t⟩ hp ⟨M', t'⟩ hp' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, badMatrices, Finset.mem_filter,
    Finset.mem_univ, true_and, T, Fintype.mem_piFinset] at hp hp'
  have ht : t = t' := by
    funext c
    by_cases hc : c ∈ J
    · have h1 := hsum M t c
      have h2 := hsum M' t' c
      rw [hp.1 c hc, zero_add] at h1
      rw [hp'.1 c hc, zero_add] at h2
      rw [← h1, ← h2]
      exact Finset.sum_congr rfl fun r _ => by rw [show M r c + _ = _ from congrFun (congrFun h r) c]
    · have h1 := hp.2 c
      have h2 := hp'.2 c
      simp only [hc, ite_false, Finset.mem_singleton] at h1 h2
      rw [h1, h2]
  subst ht
  have hM : M = M' := by
    funext r c
    exact add_right_cancel (congrFun (congrFun h r) c)
  rw [hM]

/-- The number of vectors supported in `A`. -/
theorem card_supported {R : Type} [Fintype R] [DecidableEq R] (A : Finset R) :
    (Finset.univ.filter fun v : R → ZMod 2 => ∀ r, r ∉ A → v r = 0).card = 2 ^ A.card := by
  have h : (Finset.univ.filter fun v : R → ZMod 2 => ∀ r, r ∉ A → v r = 0) =
      Fintype.piFinset fun r => if r ∈ A then Finset.univ else {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun r => ?_
    by_cases hr : r ∈ A <;> simp [hr]
  rw [h, Fintype.card_piFinset]
  have : ∀ r, (if r ∈ A then (Finset.univ : Finset (ZMod 2)) else {0}).card =
      if r ∈ A then 2 else 1 := fun c => by split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The matrix step of Section 7 of the written proof. -/
theorem exists_matrix {n b : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i ≤ b)
    (K : Finset (Finset (Fin n))) (hK : ∀ S ∈ K, ∑ i, a i + n + 1 + S.card * b ≤ n * b) :
    ∃ M : RowIdx a → ColIdx b a → ZMod 2, ∀ S ∈ K, ∀ v : RowIdx a → ZMod 2,
      (∀ r, r.1 ∉ S → v r = 0) → (∀ c, c.1 ∉ S → ∑ r, v r * M r c = 0) → v = 0 := by
  by_contra! hcon
  let A : Finset (Fin n) → Finset (RowIdx a) := fun S => S.sigma fun _ => Finset.univ
  let J : Finset (Fin n) → Finset (ColIdx b a) := fun S => Sᶜ.sigma fun _ => Finset.univ
  let V : Finset (Fin n) → Finset (RowIdx a → ZMod 2) := fun S =>
    Finset.univ.filter fun v => ∀ r, r ∉ A S → v r = 0
  have hAc : ∀ S, (A S).card = ∑ i ∈ S, a i := fun S => by simp [A, Finset.card_sigma]
  have hJc : ∀ S, (J S).card = ∑ i ∈ Sᶜ, (b - a i) := fun S => by simp [J, Finset.card_sigma]
  have hcover : (Finset.univ : Finset (RowIdx a → ColIdx b a → ZMod 2)) ⊆
      K.biUnion fun S => ((V S).filter fun v => v ≠ 0).biUnion fun v => badMatrices v (J S) := by
    intro M _
    obtain ⟨S, hS, v, h1, h2, h3⟩ := hcon M
    simp only [Finset.mem_biUnion]
    refine ⟨S, hS, v, ?_, ?_⟩
    · simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun r hr => h1 r (by simpa [A] using hr), h3⟩
    · simp only [badMatrices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun c hc => h2 c (by simpa [J] using hc)
  set B : ℕ := Fintype.card (RowIdx a → ColIdx b a → ZMod 2) with hB
  have hBpos : 0 < B := Fintype.card_pos
  have h1 : B ≤ ∑ S ∈ K, ∑ v ∈ (V S).filter (fun v => v ≠ 0), (badMatrices v (J S)).card := by
    have := Finset.card_le_card hcover
    rw [Finset.card_univ] at this
    exact this.trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun S _ => Finset.card_biUnion_le))
  have h2 : ∀ S ∈ K, (∑ v ∈ (V S).filter (fun v => v ≠ 0), (badMatrices v (J S)).card) *
      2 ^ (n + 1) ≤ B := by
    intro S hS
    have hexp : (A S).card + (n + 1) ≤ (J S).card := by
      rw [hAc, hJc]
      have e1 : ∑ i ∈ Sᶜ, (b - a i) + ∑ i ∈ Sᶜ, a i = Sᶜ.card * b := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i),
          Finset.sum_const, smul_eq_mul]
      have e2 := Finset.sum_add_sum_compl S a
      have e3 : S.card + Sᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have e4 := hK S hS
      have e5 : n * b = S.card * b + Sᶜ.card * b := by rw [← add_mul, e3]
      omega
    have h3 : ∀ v ∈ (V S).filter (fun v => v ≠ 0),
        (badMatrices v (J S)).card * 2 ^ (n + 1) * 2 ^ (A S).card ≤ B := by
      intro v hv
      have h4 := card_badMatrices (Finset.mem_filter.1 hv).2 (J S)
      refine le_trans ?_ h4
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
    have h4 := Finset.sum_le_sum h3
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h4
    have h5 : ((V S).filter fun v => v ≠ 0).card ≤ 2 ^ (A S).card :=
      (Finset.card_filter_le _ _).trans (card_supported (A S)).le
    have h6 := h4.trans (Nat.mul_le_mul_right B h5)
    rw [mul_comm (2 ^ (A S).card) B] at h6
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h3
  have h4 : K.card ≤ 2 ^ n := by
    have := Finset.card_le_univ K
    rwa [Fintype.card_finset, Fintype.card_fin] at this
  have h5 := (Nat.mul_le_mul_right (2 ^ (n + 1)) h1).trans (h3.trans (Nat.mul_le_mul_right B h4))
  rw [pow_succ, mul_comm B] at h5
  have h6 := Nat.le_of_mul_le_mul_right h5 hBpos
  have : 0 < 2 ^ n := by positivity
  omega

/-- Full row rank as solvability: with the ranks of the blocks in `S` set to zero, the indices of
the blocks in `S` can still be prescribed. -/
theorem exists_preimage {n b : ℕ} {a : Fin n → ℕ} {M : RowIdx a → ColIdx b a → ZMod 2}
    {S : Finset (Fin n)} (hM : ∀ v : RowIdx a → ZMod 2,
      (∀ r, r.1 ∉ S → v r = 0) → (∀ c, c.1 ∉ S → ∑ r, v r * M r c = 0) → v = 0)
    (t : RowIdx a → ZMod 2) :
    ∃ u : ColIdx b a → ZMod 2, (∀ c, c.1 ∈ S → u c = 0) ∧
      ∀ r, r.1 ∈ S → ∑ c, M r c * u c = t r := by
  let φ : ((ColIdx b a → ZMod 2) × (RowIdx a → ZMod 2)) →ₗ[ZMod 2] (RowIdx a → ZMod 2) :=
    { toFun := fun p r => if r.1 ∈ S then ∑ c, (if c.1 ∈ S then 0 else M r c * p.1 c) else p.2 r
      map_add' := fun p q => by
        funext r
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        split_ifs with h
        · rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        · rfl
      map_smul' := fun z p => by
        funext r
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        · rfl }
  have hsurj : LinearMap.range φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hfφ : ∀ p, f (φ p) = 0 := fun p => hf (LinearMap.mem_range_self φ p)
    have hfsum : ∀ x : RowIdx a → ZMod 2, f x = ∑ r, f (Pi.single r 1) * x r := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : (Pi.single r (x r) : RowIdx a → ZMod 2) = x r • Pi.single r 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hv := hM (fun r => f (Pi.single r 1)) (fun r hr => by
      have h1 := hfφ (0, Pi.single r 1)
      have h2 : φ (0, Pi.single r 1) = Pi.single r 1 := by
        funext r'
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · have : r' ≠ r := fun h' => hr (h' ▸ h)
          simp [Pi.single_eq_of_ne this]
        · rfl
      rwa [h2] at h1) (fun c hc => by
      have h1 := hfφ (Pi.single c 1, 0)
      rw [hfsum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · congr 1
        rw [Finset.sum_eq_single c]
        · simp [hc]
        · intro c' _ hc'
          simp [Pi.single_eq_of_ne hc']
        · simp
      · have h3 := hfφ (0, Pi.single r 1)
        have h2 : φ (0, Pi.single r 1) = Pi.single r 1 := by
          funext r'
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h'
          · have : r' ≠ r := fun h'' => h (h'' ▸ h')
            simp [Pi.single_eq_of_ne this]
          · rfl
        rw [h2] at h3
        rw [h3]; simp)
    refine hf0 (LinearMap.ext fun x => ?_)
    rw [hfsum]
    exact Finset.sum_eq_zero fun r _ => by rw [congrFun hv r]; simp
  obtain ⟨⟨u, y⟩, hu⟩ := LinearMap.range_eq_top.1 hsurj t
  refine ⟨fun c => if c.1 ∈ S then 0 else u c, fun c hc => by simp [hc], fun r hr => ?_⟩
  have h1 := congrFun hu r
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hr, ite_true] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun c _ => by split_ifs with h <;> simp [h]

end CausalTradingFairSubmarkets
