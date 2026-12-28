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
# The best causal profit when every `k` of `n` stocks look like fair coins

There are `n` stocks, each moving by a tick of `1` or `-1` at every time. A family `K` of sets of
stocks is given, and a law of the ticks is `K`-fair if the full histories of the stocks in each
member of `K` are jointly uniform. A trader holds a position in `[-1, 1]` in every stock, sees only
strictly past ticks of all stocks, starts and ends flat, and pays a linear cost.

* `fair_submarkets_synthesis` is the main theorem: equal costs and all sets of `k` stocks.
* `maxDepth_spec` and `psi_zero_cost` are the facts that make the one-stock curve well defined.
* `profit_bound` and `profit_bound_equal_costs` are Part A, and `value_limit` is Part B.
* `curve_shape`, `curve_parametric`, `maxDepth_breakpoints` and `curve_small_information` are
  Part C.
* `hindsight_level`, `hindsight_gap` and `least_dependence` are Part D.
* `sample_values` and `three_stock_example` give the numerical examples.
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

/-! ### Main theorem for `k`-fair markets -/

/-- **Best causal profit in `k`-fair markets.** Let `1 ≤ k ≤ n` and let every stock have the same
cost `c ≥ 0`. The value over all `k`-fair laws and all traders is at most `n T W_c(1 - k/n)` at
every horizon `T ≥ 1`, and the value per stock and tick tends to `W_c(1 - k/n)`. The curve `W_c` is
concave on `[0, 1]`, vanishes at `0`, and equals the hindsight level `w_c` from the threshold `r_c`
on. For `3` stocks with every pair fair and cost `3/4` the limit `W_{3/4}(1/3)` is `0.39316` up to
an error below `10⁻⁵`, while under every sequence of such laws the expected hindsight profit per
stock and tick tends to `5/12 = 0.41666…`. -/
theorem fair_submarkets_synthesis (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (c : ℝ) (hc : 0 ≤ c) :
    (∀ T : ℕ, 1 ≤ T →
        value (fun _ : Fin n => c) (allSets n k) T ≤ (n : ℝ) * T * curve c (1 - (k : ℝ) / n)) ∧
      Tendsto (fun T : ℕ => value (fun _ : Fin n => c) (allSets n k) T / ((n : ℝ) * T)) atTop
        (𝓝 (curve c (1 - (k : ℝ) / n))) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (curve c) ∧
      curve c 0 = 0 ∧
      (∀ R ∈ Set.Icc (threshold c) 1, curve c R = hindsightLevel c) ∧
      |curve (3 / 4) (1 / 3) - 0.39316| < 1e-5 ∧
      ∀ P : ∀ T : ℕ, PMF (Path 3 T), (∀ T, IsFair (allSets 3 2) (P T)) →
        Tendsto (fun T : ℕ => expect (P T) (maxProfit (fun _ : Fin 3 => 3 / 4)) / (3 * (T : ℝ)))
          atTop (𝓝 (5 / 12)) := by sorry

/-! ### The integer `M_c(β)` -/

/-- For `c ≥ 0` and `β > 0` the integer `M = M_c(β)` exists: it is the largest natural number with
`sinh (β (M - 2c)) ≤ M sinh β`. Moreover `M ≥ m = ⌊2c⌋ + 1` and `S_M(β) ≤ 0 < S_{M+1}(β)`. -/
theorem maxDepth_spec (c β : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) :
    IsGreatest {M : ℕ | Real.sinh (β * ((M : ℝ) - 2 * c)) ≤ (M : ℝ) * Real.sinh β}
        (maxDepth c β) ∧
      baseDepth c ≤ maxDepth c β ∧
      logRatio c (maxDepth c β) β ≤ 0 ∧ 0 < logRatio c (maxDepth c β + 1) β := by sorry

/-- Without cost, `M_0(β) = 1` and `ψ_0(β) = log (cosh β)` for every `β > 0`. -/
theorem psi_zero_cost (β : ℝ) (hβ : 0 < β) :
    maxDepth 0 β = 1 ∧ psi 0 β = Real.log (Real.cosh β) := by sorry

/-! ### Part A: the profit bound at every horizon -/

/-- **Part A.** Let `T ≥ 1`, let the costs be nonnegative, and let every row of the law `P` be
uniform. For every trader there are numbers `R i` in `[0, 1]` with sum at most `D / T`, where `D` is
the entropy deficit of `P`, such that the expected profit in each stock `i` is at most
`T W_{c i}(R i)`. -/
theorem profit_bound {n T : ℕ} (hT : 1 ≤ T) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (P : PMF (Path n T)) (hP : RowsUniform P)
    (h : Path n T → Fin n → Fin T → ℝ) (hh : IsTrader h) :
    ∃ R : Fin n → ℝ, (∀ i, R i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, R i ≤ deficit P / T ∧
      ∀ i, expect P (fun x => stockProfit (c i) (h x i) (x i)) ≤ T * curve (c i) (R i) := by sorry

/-- **Part A for equal costs.** If every row of the law `P` is uniform and all `n ≥ 1` stocks have
the same cost `c ≥ 0`, then at every horizon `T ≥ 1` the expected total profit of every trader is at
most `n T W_c(D / (n T))`, where `D` is the entropy deficit of `P`. -/
theorem profit_bound_equal_costs {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) (c : ℝ) (hc : 0 ≤ c)
    (P : PMF (Path n T)) (hP : RowsUniform P)
    (h : Path n T → Fin n → Fin T → ℝ) (hh : IsTrader h) :
    expect P (fun x => profit (fun _ => c) (h x) x) ≤
      (n : ℝ) * T * curve c (deficit P / ((n : ℝ) * T)) := by sorry

/-! ### Part B: the exact value -/

/-- **Part B.** Let the costs be nonnegative and let `K` be a family of nonempty sets that covers
all stocks. The maximum that defines `V*` is attained, the value is at most `T V*` at every horizon
`T ≥ 1`, and the value divided by `T` tends to `V*`. The family enters `V*` only through the size of
its largest member. -/
theorem value_limit {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K) :
    IsGreatest (budgetTotals c ((n : ℝ) - maxSize K)) (optimum c K) ∧
      (∀ T : ℕ, 1 ≤ T → value c K T ≤ T * optimum c K) ∧
      Tendsto (fun T : ℕ => value c K T / T) atTop (𝓝 (optimum c K)) := by sorry

/-! ### Part C: the shape of the curve -/

/-- **Part C1.** For `c ≥ 0` the function `ψ_c` is convex and continuously differentiable on
`(0, ∞)`. The threshold satisfies `0 < r_c ≤ 1`. The curve `W_c` is concave and continuous on
`[0, 1]`, vanishes at `0`, is strictly increasing on `[0, r_c]` and equals `w_c` on `[r_c, 1]`. -/
theorem curve_shape (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi 0) (psi c) ∧ ContDiffOn ℝ 1 (psi c) (Set.Ioi 0) ∧
      threshold c ∈ Set.Ioc (0 : ℝ) 1 ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (curve c) ∧ ContinuousOn (curve c) (Set.Icc 0 1) ∧
      curve c 0 = 0 ∧ StrictMonoOn (curve c) (Set.Icc 0 (threshold c)) ∧
      ∀ R ∈ Set.Icc (threshold c) 1, curve c R = hindsightLevel c := by sorry

/-- **Part C2.** For `c ≥ 0` and `0 < R < r_c` some `β > 0` satisfies
`R log 2 = β ψ_c'(β) - ψ_c(β)`, and `W_c(R) = ψ_c'(β)` for every such `β`. -/
theorem curve_parametric (c : ℝ) (hc : 0 ≤ c) (R : ℝ) (hR : R ∈ Set.Ioo 0 (threshold c)) :
    (∃ β : ℝ, 0 < β ∧ R * Real.log 2 = β * deriv (psi c) β - psi c β) ∧
      ∀ β : ℝ, 0 < β → R * Real.log 2 = β * deriv (psi c) β - psi c β →
        curve c R = deriv (psi c) β := by sorry

/-- **Part C3.** Let `c > 0` and `m = ⌊2c⌋ + 1`. There are numbers `b j` such that, for every
integer `j ≥ m + 1`, `b j` is the only positive root `β` of `sinh (β (j - 2c)) = j sinh β`. They are
strictly decreasing over `j ≥ m + 1` and tend to `0`. The integer `M_c(β)` is `m` for `β > b (m +
1)` and `j` for `b (j + 1) < β ≤ b j` with `j ≥ m + 1`, and it takes every integer value from `m`
on. -/
theorem maxDepth_breakpoints (c : ℝ) (hc : 0 < c) :
    ∃ b : ℕ → ℝ,
      (∀ j : ℕ, baseDepth c + 1 ≤ j →
        0 < b j ∧ Real.sinh (b j * ((j : ℝ) - 2 * c)) = (j : ℝ) * Real.sinh (b j) ∧
          ∀ β : ℝ, 0 < β → Real.sinh (β * ((j : ℝ) - 2 * c)) = (j : ℝ) * Real.sinh β →
            β = b j) ∧
      StrictAntiOn b (Set.Ici (baseDepth c + 1)) ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ β : ℝ, b (baseDepth c + 1) < β → maxDepth c β = baseDepth c) ∧
      (∀ j : ℕ, baseDepth c + 1 ≤ j → ∀ β ∈ Set.Ioc (b (j + 1)) (b j), maxDepth c β = j) ∧
      ∀ j : ℕ, baseDepth c ≤ j → ∃ β : ℝ, 0 < β ∧ maxDepth c β = j := by sorry

/-- **Part C4.** For every fixed `c ≥ 0`, `W_c(R) = √(2 R log 2) + O(R^{5/6})` as `R → 0+`. The
leading term does not depend on the cost. -/
theorem curve_small_information (c : ℝ) (hc : 0 ≤ c) :
    (fun R : ℝ => curve c R - √(2 * R * Real.log 2)) =O[𝓝[>] 0]
      fun R : ℝ => R ^ ((5 : ℝ) / 6) := by sorry

/-! ### Part D: the gap to hindsight -/

/-- **Part D, hindsight level.** Let the costs be nonnegative and let `K` be a family of nonempty
sets that covers all stocks. The hindsight profit is a maximum over position paths. Its expectation
is the same number `A T` under all `K`-fair laws with horizon `T`, and `A T / T` tends to
`∑ i, w_{c i}`. -/
theorem hindsight_level {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (K : Finset (Finset (Fin n))) (hK : IsCover K) :
    (∀ (T : ℕ) (x : Path n T),
        IsGreatest {v : ℝ | ∃ g : Fin n → Fin T → ℝ, IsPosition g ∧ v = profit c g x}
          (maxProfit c x)) ∧
      ∃ A : ℕ → ℝ,
        (∀ (T : ℕ) (P : PMF (Path n T)), IsFair K P → expect P (maxProfit c) = A T) ∧
        Tendsto (fun T : ℕ => A T / T) atTop (𝓝 (∑ i, hindsightLevel (c i))) := by sorry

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
        ∑ i, threshold (c i) ≤ (n : ℝ) - maxSize K) := by sorry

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
      (∑ i, threshold (c i)) := by sorry

/-! ### Sample values -/

/-- Four values of the curve, each to five decimal places (rounded down), and the hindsight levels
at the three positive costs. -/
theorem sample_values :
    curve 0 (1 / 2) ∈ Set.Ico (0.77994 : ℝ) 0.77995 ∧
      (curve (1 / 4) (1 / 2) ∈ Set.Ico (0.61164 : ℝ) 0.61165 ∧ hindsightLevel (1 / 4) = 3 / 4) ∧
      (curve (1 / 2) (1 / 3) ∈ Set.Ico (0.45794 : ℝ) 0.45795 ∧ hindsightLevel (1 / 2) = 1 / 2) ∧
      (curve (3 / 4) (1 / 3) ∈ Set.Ico (0.39316 : ℝ) 0.39317 ∧
        hindsightLevel (3 / 4) = 5 / 12) := by sorry

/-- Three stocks, every pair fair, cost `3/4`. At every horizon `T ≥ 1` no trader averages more than
`0.39317` per stock and tick under any such law. At all large horizons some such law and some trader
average more than `0.39316`. The expected hindsight profit per stock and tick tends to `5/12` under
every sequence of such laws. -/
theorem three_stock_example :
    (∀ T : ℕ, 1 ≤ T → ∀ (P : PMF (Path 3 T)) (h : Path 3 T → Fin 3 → Fin T → ℝ),
        IsFair (allSets 3 2) P → IsTrader h →
        expect P (fun x => profit (fun _ => 3 / 4) (h x) x) / (3 * (T : ℝ)) ≤ 0.39317) ∧
      (∀ᶠ T : ℕ in atTop, ∃ (P : PMF (Path 3 T)) (h : Path 3 T → Fin 3 → Fin T → ℝ),
        IsFair (allSets 3 2) P ∧ IsTrader h ∧
        0.39316 < expect P (fun x => profit (fun _ => 3 / 4) (h x) x) / (3 * (T : ℝ))) ∧
      ∀ P : ∀ T : ℕ, PMF (Path 3 T), (∀ T, IsFair (allSets 3 2) (P T)) →
        Tendsto (fun T : ℕ => expect (P T) (maxProfit (fun _ : Fin 3 => 3 / 4)) / (3 * (T : ℝ)))
          atTop (𝓝 (5 / 12)) := by sorry

end CausalTradingFairSubmarkets
