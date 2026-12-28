/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Markets, traders and the one-stock curve

The definitions used by the statements about causal trading in markets whose small groups of stocks
look like independent fair coins. They are the same as in `Challenge.lean`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace CausalTradingFairSubmarkets

/-! ### Markets -/

/-- The tick histories of `n` stocks over `T` ticks. Every tick is an element of `ℤˣ = {1, -1}`.
The entry `x i t` is tick `t + 1` of stock `i`, for `t = 0, …, T - 1`. -/
abbrev Path (n T : ℕ) : Type := Fin n → Fin T → ℤˣ

/-- The law `P` is `K`-fair: for every set `S` in the family `K`, the joint history of the stocks in
`S` is uniform, so each of its `2 ^ (|S| * T)` possible values has probability
`2 ^ (-(|S| * T))`. -/
def IsFair {n T : ℕ} (K : Finset (Finset (Fin n))) (P : PMF (Path n T)) : Prop :=
  ∀ S ∈ K, ∀ y : S → Fin T → ℤˣ,
    P.map (fun (x : Path n T) (i : S) => x i) y = (2 ^ (S.card * T))⁻¹

/-- Every single row of the law `P` is uniform on `{1, -1} ^ T`: each of the `2 ^ T` possible
histories of a stock has probability `2 ^ (-T)`. -/
def RowsUniform {n T : ℕ} (P : PMF (Path n T)) : Prop :=
  ∀ (i : Fin n) (y : Fin T → ℤˣ), P.map (fun x : Path n T => x i) y = (2 ^ T)⁻¹

/-- The family `K` consists of nonempty sets of stocks and covers all stocks. -/
def IsCover {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ K, S.Nonempty) ∧ ∀ i : Fin n, ∃ S ∈ K, i ∈ S

/-- The family of all sets of exactly `k` stocks. -/
def allSets (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard k Finset.univ

/-- The number `κ`: the size of the largest member of the family `K`, or `0` if `K` is empty. -/
def maxSize {n : ℕ} (K : Finset (Finset (Fin n))) : ℕ :=
  K.sup Finset.card

/-- The expectation of `f` under the law `P`. -/
noncomputable def expect {n T : ℕ} (P : PMF (Path n T)) (f : Path n T → ℝ) : ℝ :=
  ∑ x, (P x).toReal * f x

/-- The entropy deficit `D = n * T - H(P)` in bits, where `H(P)` is the Shannon entropy
`-∑ x, P x * log₂ (P x)`. -/
noncomputable def deficit {n T : ℕ} (P : PMF (Path n T)) : ℝ :=
  (n : ℝ) * T - (∑ x, Real.negMulLog (P x).toReal) / Real.log 2

/-! ### Trading -/

/-- The position `g_t` in one stock during tick `t = 1, …, T`, extended by `g_t = 0` for every other
natural number `t`. In particular `g_0 = g_{T+1} = 0`. -/
noncomputable def held {T : ℕ} (g : Fin T → ℝ) (t : ℕ) : ℝ :=
  if h : 1 ≤ t ∧ t - 1 < T then g ⟨t - 1, h.2⟩ else 0

/-- The profit in one stock with cost `c` per unit traded:
`∑_{t=1}^{T} g_t * x_t - c * ∑_{t=1}^{T+1} |g_t - g_{t-1}|`. The second sum includes the opening
trade from `0` and the closing trade to `0`. -/
noncomputable def stockProfit {T : ℕ} (c : ℝ) (g : Fin T → ℝ) (x : Fin T → ℤˣ) : ℝ :=
  ∑ t, g t * ((x t : ℤ) : ℝ) - c * ∑ t ∈ Finset.range (T + 1), |held g (t + 1) - held g t|

/-- The total profit over all stocks, where stock `i` has cost `c i`. -/
noncomputable def profit {n T : ℕ} (c : Fin n → ℝ) (g : Fin n → Fin T → ℝ) (x : Path n T) : ℝ :=
  ∑ i, stockProfit (c i) (g i) (x i)

/-- A position path: every position lies in `[-1, 1]`. -/
def IsPosition {n T : ℕ} (g : Fin n → Fin T → ℝ) : Prop :=
  ∀ i t, |g i t| ≤ 1

/-- A trader: `h x i t` is the position in stock `i` during tick `t` when the ticks are `x`. All
positions lie in `[-1, 1]`, and the positions at tick `t` depend only on the ticks of all stocks
strictly before `t`. -/
def IsTrader {n T : ℕ} (h : Path n T → Fin n → Fin T → ℝ) : Prop :=
  (∀ x, IsPosition (h x)) ∧
    ∀ (t : Fin T) (x y : Path n T), (∀ i, ∀ s < t, x i s = y i s) → ∀ i, h x i t = h y i t

/-- The value `V_T(K)`: the supremum of the expected profit over all `K`-fair laws and all
traders. -/
noncomputable def value {n : ℕ} (c : Fin n → ℝ) (K : Finset (Finset (Fin n))) (T : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (P : PMF (Path n T)) (h : Path n T → Fin n → Fin T → ℝ),
    IsFair K P ∧ IsTrader h ∧ v = expect P (fun x => profit c (h x) x)}

/-- The hindsight profit: the supremum of the profit over all position paths, chosen with knowledge
of all of `x`. By `hindsight_level` it is a maximum when the costs are nonnegative. -/
noncomputable def maxProfit {n T : ℕ} (c : Fin n → ℝ) (x : Path n T) : ℝ :=
  sSup {v : ℝ | ∃ g : Fin n → Fin T → ℝ, IsPosition g ∧ v = profit c g x}

/-- The gap to hindsight `G_T`: the expected amount by which the hindsight profit exceeds the profit
of the trader `h` under the law `P`. -/
noncomputable def regret {n T : ℕ} (c : Fin n → ℝ) (P : PMF (Path n T))
    (h : Path n T → Fin n → Fin T → ℝ) : ℝ :=
  expect P (fun x => maxProfit c x - profit c (h x) x)

/-! ### The one-stock curve -/

/-- The natural number `m = ⌊2 * c⌋₊ + 1`, which is `⌊2 * c⌋ + 1` for `c ≥ 0`. -/
noncomputable def baseDepth (c : ℝ) : ℕ :=
  ⌊2 * c⌋₊ + 1

/-- The integer `M_c(β)`: the largest natural number `M` with `sinh (β (M - 2c)) ≤ M sinh β`. By
`maxDepth_spec` it exists for `c ≥ 0` and `β > 0`. -/
noncomputable def maxDepth (c β : ℝ) : ℕ :=
  sSup {M : ℕ | Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ (M : ℝ) * Real.sinh β}

/-- The function `S_j(β) = log (sinh (β (j - 2c)) / (j sinh β))`, used for integers `j > 2c` and
`β > 0`. -/
noncomputable def logRatio (c : ℝ) (j : ℕ) (β : ℝ) : ℝ :=
  Real.log (Real.sinh (β * ((j : ℝ) - 2 * c)) / ((j : ℝ) * Real.sinh β))

/-- The function `ψ_c(β) = S_{M+1}(β) / M - S_M(β) / (M + 1)` with `M = M_c(β)`, used for
`β > 0`. -/
noncomputable def psi (c β : ℝ) : ℝ :=
  logRatio c (maxDepth c β + 1) β / (maxDepth c β : ℝ) -
    logRatio c (maxDepth c β) β / ((maxDepth c β : ℝ) + 1)

/-- The curve `W_c(R) = inf_{β > 0} (R log 2 + ψ_c(β)) / β`, used for `0 ≤ R ≤ 1`. -/
noncomputable def curve (c R : ℝ) : ℝ :=
  sInf ((fun β : ℝ => (R * Real.log 2 + psi c β) / β) '' Set.Ioi 0)

/-- The threshold `r_c = h₂(1 / (m + 1)) / m`, where `m = ⌊2c⌋₊ + 1` and `h₂` is the binary entropy
in bits. -/
noncomputable def threshold (c : ℝ) : ℝ :=
  Real.binEntropy (1 / ((baseDepth c : ℝ) + 1)) / Real.log 2 / (baseDepth c : ℝ)

/-- The hindsight level `w_c = (2m - 2c) / (m (m + 1))`, where `m = ⌊2c⌋₊ + 1`. -/
noncomputable def hindsightLevel (c : ℝ) : ℝ :=
  (2 * (baseDepth c : ℝ) - 2 * c) / ((baseDepth c : ℝ) * ((baseDepth c : ℝ) + 1))

/-- The totals `∑ i, W_{c i}(R i)` over all vectors `R` with entries in `[0, 1]` and sum at most
`B`. -/
def budgetTotals {n : ℕ} (c : Fin n → ℝ) (B : ℝ) : Set ℝ :=
  {v : ℝ | ∃ R : Fin n → ℝ, (∀ i, R i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, R i ≤ B ∧
    v = ∑ i, curve (c i) (R i)}

/-- The optimum `V*`: the largest total `∑ i, W_{c i}(R i)` over all vectors `R` with entries in
`[0, 1]` and sum at most `n - κ`, where `κ` is the size of the largest member of `K`. By
`value_limit` the maximum is attained when the costs are nonnegative and `K` covers all stocks. -/
noncomputable def optimum {n : ℕ} (c : Fin n → ℝ) (K : Finset (Finset (Fin n))) : ℝ :=
  sSup (budgetTotals c ((n : ℝ) - maxSize K))

end CausalTradingFairSubmarkets
