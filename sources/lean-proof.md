# How the Lean proof follows the written proof

This table goes through `proof.md` from start to end. The status `proved` means that Lean proves the written step. The status `replaced` means that Lean takes another route, or proves less than the written step because less is enough. The row then says what Lean proves. No cited result is assumed.

File names refer to the folder `CausalTradingFairSubmarkets`. Throughout, `c ≥ 0` is a cost, `β > 0` is the parameter, `M = maxDepth c β` is `M_c(β)`, and `m = baseDepth c = ⌊2c⌋ + 1`, unless a row says otherwise.

## What differs from the written proof

1. **One stock, upper bound.** Lean has no conditional entropies. The information about stock `i` is `info P i`, the supremum of the expected sums of admissible scores (`Upper.lean`). A score `l t x u` depends on the ticks of all stocks before `t` and satisfies `exp (l t x 1) + exp (l t x (-1)) ≤ 2`. One use of Gibbs' inequality bounds the sum of `info P i` over all stocks by `D log 2`, the deficit in nats. This takes the place of the chain rule and of subadditivity.
2. **No error term.** The written proof removes the constant in Lemma 4 with many copies of the system. Lean starts the first cycle at the depth `d₀` that minimises the difference of the two potentials, and the constant is then at most `0`.
3. **Real positions.** The written proof rounds positions to `±1` at random. Lean works with positions in `[-1, 1]` through the interpolated potential `potL` and the weighted inequality of arithmetic and geometric means.
4. **Number of cycles.** Lemma 2 is replaced by the quadratic potential `potV`. Under fair ticks the sum of the constants `log κ_U`, `log κ_D` collected so far plus `potV` at the current depth has conditional drift `-ψ_c(β)` per tick. The sum of the constants alone need not have a constant drift.
5. **Coding.** Shannon's rate-distortion theorem is not used. On all long enough blocks, for all but a small fraction of the tick paths, the strategies of the optimal market with a large profit have enough weight (`good_weight`). A greedy choice then gives a codebook (`exists_cover`).
6. **Convexity of `ψ_c`.** It is proved by calculus (`psi_convexOn`), not by the duality (5.1).
7. **Hindsight level.** Both bounds of Lemma 8 come from the results for one stock, and the clipped walk is not needed.
8. **Least dependence.** The choice of parameters by stages is replaced by an almost minimal value of one error functional at every horizon.

## Section 1: the integer `M` and an identity

| Written step | Status | Lean |
|---|---|---|
| Lemma 1: the set `f(x) ≤ 0` is an interval `[0, x*]` with `2c + 1 ≤ x* < ∞` | replaced | Lean uses natural numbers only. `depthSet_bddAbove` (`Depth.lean`) bounds the set of all natural `M` with `sinh (β (M - 2c)) ≤ M sinh β`. `logRatio_succ_pos` and `logRatio_pos_of_lt` (`Breakpoints.lean`) show for a natural number `j > 2c` that `S_j(β) ≥ 0` implies `S_k(β) > 0` for every `k > j` |
| Lemma 1: `M` exists, `M ≥ m > 2c`, `f(M) ≤ 0 < f(M + 1)` | proved | `maxDepth_spec`, `baseDepth_mem`, `lt_baseDepth` (`Depth.lean`). The signs are stated as `S_M(β) ≤ 0 < S_{M+1}(β)` |
| Lemma 1: `f(j) ≤ 0` for `0 ≤ j ≤ M` | replaced | `le_maxDepth_iff` (`Breakpoints.lean`) gives `j ≤ M ↔ S_j(β) ≤ 0` for `j ≥ m`. Smaller `j` are not needed |
| Lemma 1: at most one zero in `(2c, ∞)` for `c > 0` | replaced | For consecutive integers this is `logRatio_succ_pos`: `S_j(β) = 0` implies `S_{j+1}(β) > 0` for `j > 2c` |
| Identity (1.1) | proved | `potV_top` (`Potential.lean`), in the form `v(M) = log κ_D` for the quadratic `v(d) = -ψ d² - (ψ + log κ_U) d` with `ψ = ψ_c(β)`. After division by `M + 1` this is (1.1) |

## Section 2: cycles and the functions `F`

| Written step | Status | Lean |
|---|---|---|
| Orientation, depth and labels | proved | Definitions `step`, `stateAt`, `gain` (`Cycles.lean`). The first cycle may start at a depth `d₀` with `0 ≤ d₀ ≤ M - 1` |
| Lemma 2: the expected numbers of labels `U` and `D` up to `O(1)` | replaced | `gain_potV_sum` (`Cycles.lean`) and `sum_gainSum` (`Upper.lean`): under fair ticks, the expectation of the sum of the constants after `t` ticks plus `v` at the current depth equals `v(d₀) - t ψ_c(β)`. The two counts are not computed separately, because only this combination is used |
| Lemma 3(a): `F_o(d) > 0` for `-1 ≤ d ≤ M`, and `F_o(0) = e^{-oβc}` | proved | `potF_pos`, `potF_zero` (`Potential.lean`), with `F_o(d) = e^{oβ(d-c)} G_o(d)` and `G_o` as `potG` |
| Lemma 3(b): the values at `-1` and `M` | proved | `potF_bot`, `potF_top` |
| Lemma 3(c): the averaging identity | proved | `potF_harmonic`, from `potG_affine` |
| Lemma 3(d): `e^{-2βc} ≤ F_+/F_- ≤ e^{2βc}` for `0 ≤ d ≤ M - 1` | proved | `potF_neg_le`, `potF_one_le` |
| (2.1): `q` is a positive probability on the two ticks | replaced | `exp_score_sum_le` (`Cycles.lean`): for a position in `[-1, 1]` the exponentials of the scores of the two ticks add up to at most `2`. For positions `±1`, `potG_mul_exp_score` (`Mixture.lean`) writes the exponential of the score, which is `2q`, through a ratio of values of `G_o` |

## Section 3: upper bound for one stock

| Written step | Status | Lean |
|---|---|---|
| Lemma 4, Step 1: the telescoping sum along a path | proved | `score_sum_ge` (`Cycles.lean`) and `stockProfit_le_score` (`Upper.lean`), for all real positions. `potL_sub_le` bounds the effect of a trade by `βc` per unit |
| Lemma 4, Step 1: Gibbs' inequality for the conditional laws | replaced | `sum_mul_log_le` (`Average.lean`) is Gibbs' inequality on a finite set. `sum_score_le` (`Upper.lean`) applies it once to the whole array, with `prod_predictable_le` for the product of the predictable factors |
| Lemma 4, Step 2: general positions by random rounding | replaced | `potL_step` (`Potential.lean`): the one-step inequality for a position in `[-1, 1]` |
| Lemma 4, Step 3: removal of the constant by copies | replaced | `expect_stockProfit_le` (`Upper.lean`): for the best initial depth `d₀`, `β` times the expected profit is at most the expected sum of the scores plus `T ψ_c(β)`. The rows of the law are uniform, and the positions need not be causal |
| (3.1) | replaced | `expect_trader_le` (`Upper.lean`): for `T ≥ 1`, a law `P` with uniform rows and positions in `[-1, 1]` that depend only on the strictly earlier ticks of the array, the expected profit in stock `i` is at most `T W_c(info P i / (T log 2))`. General filtrations and the number `J` are not treated, and no relation between `J` and `info P i` is stated. `info_mem` gives `0 ≤ info P i ≤ T log 2` |

## Section 4: a market that attains the bound

| Written step | Status | Lean |
|---|---|---|
| Strategies for one stock | replaced | Definition `IsStrategy` (`Strategy.lean`), with real positions in `[-1, 1]`, so the strategies do not form a finite set. The strategies `mixStrategy` of the optimal market have positions `1` and `-1` and are indexed by an initial sign and two coins for every tick, a finite set at each horizon |
| Claim 1: `\|τ\| < 1` | replaced | The number `τ` is not introduced. `nu` is defined through the slopes of the affine functions `G_1` and `G_{-1}`, and `nu_mem` (`Mixture.lean`) proves `0 < ν < 1` |
| Claim 1: `ν ≤ (1 - ν) e^{βδ}` | replaced | `nu_le_top` proves the consequence that the process needs, `ν ≤ (1 - ν) G_{-1}(M)`, which is `ν ≤ p_D` |
| Claim 2 | proved | `mix_eq_one`: `ν G_1(d) + (1 - ν) G_{-1}(d) = 1` for every real `d`. With `potG_bot` and `potG_top` (`Potential.lean`), the depths `-1` and `M` give Claim 2 |
| `p_U ≥ ν` and `p_D ≥ ν` | proved | `one_le_potG_bot`, `nu_le_top`. `switchU_mem` and `switchD_mem` state that the switching probabilities lie in `[0, 1]` |
| The process | proved | Definitions `nextRel`, `relAt`, `posAt`, `coinWt` (`Process.lean`). The auxiliary variable is the initial relative position with two coins for every tick |
| The ticks are uniform | proved | `mixture_step`, `sum_mixture_rel`, `sum_mixture` (`Process.lean`): for every tick path, the likelihood ratios averaged over the auxiliary variable equal `1` |
| Strategy form | proved | `mixStrategy`, `isStrategy_mix` (`Strategy.lean`) |
| The formula for `I(σ; x)` | replaced | Mutual information is not defined in Lean. The sum of the scores is the logarithm of the likelihood ratio, and `sum_mixture` with `scoreSum_eq` carries the argument |
| The computation has no loss | proved | `potL_switch`, `scoreSum_eq` (`Process.lean`) |
| Lemma 5 | replaced | `mixture_lower` (`Strategy.lean`): for every tick path, the average over the strategies of `exp (β · profit + sum of the constants)` is at least a positive number that does not depend on `T`. This pointwise bound is what the coding step uses |

## Section 5: duality

| Written step | Status | Lean |
|---|---|---|
| Lemma 6: `ω = W_c` on `R > 0`, with `ω` monotone, concave and between `0` and `1` | replaced | The function `ω` is not defined in Lean, and `W_c` is used directly. For `R ≥ 0`, `curve_nonneg`, `curve_mono` and `curve_concaveOn` (`Depth.lean`, `Shape.lean`) give the properties of `W_c` that are used. The bound `ω ≤ W_c` is replaced by `expect_trader_le`, and `ω ≥ W_c` by `exists_code` (`Code.lean`) for `0 < R < r_c` |
| (5.1) and the convexity of `ψ_c` | replaced | `psi_convexOn` (`Pieces.lean`): the derivative of each smooth piece is nondecreasing (`psiPieceSlope_monotoneOn`), and the derivatives of neighbouring pieces agree at the breakpoints. (5.1) itself is not needed. The inequality `ψ_c ≥ 0` is `psi_pos` (`Depth.lean`) |

## Section 6: Part A and the upper bound in Part B

| Written step | Status | Lean |
|---|---|---|
| `D ≥ ∑ D_i` by the chain rule and subadditivity | replaced | `sum_info_le` (`Upper.lean`): the sum of `info P i` over the stocks is at most `D log 2` |
| Part A for each stock | proved | `profit_bound`, with `R_i = info P i / (T log 2)` |
| Part A for equal costs | proved | `profit_bound_equal_costs` |
| `D ≤ (n - κ) T` for a `K`-fair law | proved | `deficit_le_of_isFair` (`Uniform.lean`), `deficit_le_maxSize` (`Value.lean`), from the bound `2^(-\|S\|T)` for the probability of every path |
| `E Π ≤ T V*` | proved | `expect_profit_le`, `value_le` (`Value.lean`) |
| The maximum in `V*` exists | proved | `optimum_isGreatest` (`Value.lean`) |
| `V* = n W_c(1 - κ/n)` for equal costs | proved | `optimum_equal_costs` (`Main.lean`), for `n ≥ 1` and every family. For the family of all `k`-sets with `k ≤ n`, `maxSize_powersetCard` gives `κ = k` |

## Section 7: the lower bound in Part B

| Written step | Status | Lean |
|---|---|---|
| The case `κ = n` | proved | First case in the proof of `value_ge` (`Value.lean`) |
| Shrinking an optimal vector | replaced | `exists_interior` (`Value.lean`), for a budget of at least `1`, which `n - κ` is when `κ < n`. It caps every rate at `r_{c_i}` and mixes the result with a positive vector, so a rate `0` goes up. The new rates lie strictly between `0` and `r_{c_i}`, their sum is strictly below the budget, and the total `∑ W_{c_i}(R_i)` falls by at most `ε`, for any given `ε > 0` |
| (7.1) | replaced | `exists_good_market` (`Achieve.lean`): for a cover `K`, rates `0 < R_i < r_{c_i}` with `∑ R_i < n - κ` and `ε > 0`, at every large horizon `T` some `K`-fair law and some trader have expected profit at least `T (∑ W_{c_i}(R_i) - ε)`. The written step has `ω_i` and all rates `0 ≤ R_i < 1`. The smaller range is enough, because `exists_interior` moves an optimal vector into it |
| Codebooks by Shannon's theorem | replaced | `typical_gain`, `typical_moment` (`Typical.lean`), `exists_tilt`, `good_weight` (`Mass.lean`) and `exists_cover` (`Cover.lean`). Let `0 < R < r_c`, and let `β > 0` satisfy `R log 2 = β ψ_c'(β) - ψ_c(β)`. For all `ε, δ > 0` and every large `b` there is a mixture of strategies such that, for all but a fraction `δ` of the paths, the strategies with profit at least `b (W_c(R) - ε)` have weight at least `exp (-b (R log 2 + ε))`. A greedy choice of strategies on the whole block of `b` ticks covers most of these paths |
| Joining strategies does not lower the profit | proved | `sum_stockProfit_le`, `stockProfit_place` (`Blocks.lean`), used for the blocks of the market |
| Bins of equal size, with a pool for the leftover paths | proved | `exists_equal_bins` (`Cover.lean`). A bin made of leftover paths gets some strategy of the codebook in place of the flat one |
| (7.2) | replaced | `exists_code` (`Code.lean`): for `0 < R < r_c`, `ε > 0` and every large `b`, the mean profit over all `2^b` paths is at least `b (W_c(R) - ε)`, with an index of at most `b (R + ε)` bits |
| The matrix `Q` | proved | `card_badMatrices`, `exists_matrix` (`RandomMatrix.lean`), by counting matrices. `exists_preimage` restates the rank property as solvability |
| The market | proved | Definitions `ticks` and `market` (`CodedMarket.lean`). The ticks after the last complete block come from one more block that is cut off, where the written proof uses independent fair ticks |
| `K`-fairness | proved | `codes_surjective`, `isFair_market` (`CodedMarket.lean`), by `uniformOn_map_addHom` |
| The trader and the bound on `V_T(K)` | replaced | For a block length `b > 0`, `isTrader_trader` (`Trader.lean`) shows that playing a causal strategy in every complete block after the first, chosen by the index computed from the ticks of the block before, gives a trader. For nonnegative costs, `codeProfit_le` bounds its profit in each stock on every path of the coded market from below by the code profits of the complete blocks after the first. If the rows of the market are uniform, `expect_trader_ge` bounds its expected profit from below by the number of these blocks times the sum of the mean code profits. These lemmas do not mention `V_T(K)`. `exists_good_market` (`Achieve.lean`) combines them with `W_{c_i}(R_i)` in place of `ω_i(R_i)`, for the rates in the row on (7.1), and `value_ge` (`Value.lean`) passes to the value through `le_value` (`Market.lean`) |
| The limits `T → ∞`, `b → ∞`, `ε → 0` | proved | `exists_good_market`, `value_ge`, `value_limit`. No rate of convergence is given |
| (7.3): the deficit equals `(N - 1) ∑ a_i` | replaced | `deficit_market_le` (`CodedMarket.lean`): for `T ≥ b` the deficit is at most `n b + ⌊T/b⌋ ∑ a_i`. Only an upper bound is used |

## Section 8: the shape of the curve

| Written step | Status | Lean |
|---|---|---|
| C3: `S_j` is strictly increasing for `c > 0`, `j ≥ m + 1` | proved | `ratioSlope_pos`, `logRatio_strictMonoOn` (`Breakpoints.lean`) |
| C3: the limits of `S_j` at `0` and `∞`, and the zero `β_j` | replaced | `exists_root` finds a point with `S_j ≤ 0` and a point with `S_j ≥ 0` and uses the intermediate value theorem. The two limits are not needed |
| C3: the order and limit of the `β_j`, and `M_c` between them | proved | `maxDepth_breakpoints` |
| `c = 0`: `M = 1` and `ψ_0 = log cosh` | proved | `psi_zero_cost` (`Depth.lean`) |
| (8.1) for all `β` | replaced | `sinh_mul_of_root` (`Pieces.lean`) is the identity at a zero of `S_j`, in terms of `sinh`. Only this case is used |
| Neighbouring pieces agree with their derivatives at `β_j` | proved | `psiPiece_eq_of_root`, `psiPieceSlope_eq_of_root` (`Pieces.lean`) |
| `ψ_c` is continuously differentiable | proved | `hasDerivAt_psi`, `continuousAt_psiSlope` (`Pieces.lean`), and `curve_shape` |
| (8.2) with exponentially small `η` and `η'` | replaced | `tendsto_psi_sub` (`Pieces.lean`): `ψ_c(β) - w_c β + r_c log 2` tends to `0`. No rate is proved, and `η'` is not used |
| `η ≥ 0` | proved | `level_mul_le` (`Shape.lean`) |
| Behaviour at zero, `W_c(0) = 0` | proved | `psi_small` (`Small.lean`), `tendsto_psi_zero`, `curve_zero` (`Shape.lean`) |
| C1: concave, monotone, continuous | proved | `curve_concaveOn`, `curve_mono`, `curve_continuousOn` (`Shape.lean`), all on `R ≥ 0` |
| C1: plateau and strict increase | proved | `curve_eq_level`, `curve_lt_level`, `curve_strictMonoOn`, `curve_shape` (`Shape.lean`) |
| C2: for `0 < R < r_c`, `β ψ_c' - ψ_c` takes the value `R log 2` at some `β > 0` | proved | `curve_parametric` (`Shape.lean`), by continuity and the intermediate value theorem. That this function is monotone, and its limit at infinity, are not needed |
| C2: the infimum is attained at every such `β` and equals `ψ_c'(β)` | proved | `curve_parametric`, from the tangent inequality `psi_tangent` (`Pieces.lean`) |

## Section 9: small information

| Written step | Status | Lean |
|---|---|---|
| The size of `M` for `c > 0` | proved | `maxDepth_size` (`Small.lean`), in the variable `t` with `β = t³` |
| Lemma 7 | proved | `psi_mul_eq`, `numerator_bound`, `psi_small_of_pos`, `psi_small` (`Small.lean`). The bound reads `\|ψ_c(t³) - t⁶/2\| ≤ K t⁸` for `0 < t ≤ t₀` |
| C4, with its three ranges of `β` | proved | `curve_small_bound`, `curve_small_information` (`SmallCurve.lean`). The ranges are split at `v = 2t`, where `β = v³` and `R log 2 = t⁶/2` |

## Section 10: hindsight

| Written step | Status | Lean |
|---|---|---|
| Lemma 8, upper bound by the clipped walk | replaced | `meanBest_le` (`Hindsight.lean`): the mean hindsight profit of one stock is at most `T w_c` for `T ≥ 1`. It applies `expect_stockProfit_le`, which holds for positions that look ahead, and bounds every score by `log 2` |
| Lemma 8, lower bound by Part B with `k = 1` | replaced | `meanBest_ge` (`Hindsight.lean`): the hindsight optimum is at least as good as the code of `exists_code` for a rate just below `r_c` |
| Lemma 8 | proved | `tendsto_meanBest` |
| The hindsight mean is the same for all `K`-fair laws | proved | `expect_maxProfit`, `hindsight_level` (`Hindsight.lean`), for a cover `K` |
| The infimum of `G_T / T` and its limit | proved | `sInf_regret`, `hindsight_gap` (`Gap.lean`) |
| The limit is `≥ 0`, and `0` exactly for `∑ r_{c_i} ≤ n - κ` | proved | `optimum_le_level`, `gap_eq_zero_iff` (`Gap.lean`) |
| Least dependence, lower bound by limit points | replaced | `deficit_ge_of_regret` (`Gap.lean`): for a cover `K` and a sequence of `K`-fair laws and traders, one for each horizon `T`, with `G_T = o(T)`, and for every `δ > 0`, eventually `D_T / T ≥ ∑ r_{c_i} - δ`. In place of limit points it uses a uniform positive loss of `W_{c_i}(R_i)` against `w_{c_i}` for rates `0 ≤ R_i < r_{c_i} - δ/(n + 1)` |
| Attainment when `∑ r_{c_i} = n - κ`, and when `∑ r_{c_i} < n - κ` with all `r_{c_i} < 1` | replaced | `exists_near_optimal` (`Gap.lean`) treats all cases at once, with rates just below `r_{c_i}` |
| Attainment when some `r_{c_i} = 1`, by bins with one path | replaced | Also `exists_near_optimal`. A rate just below `1` is enough, so no separate market is needed |
| Parameters by stages | replaced | In `least_dependence` (`Gap.lean`) the law and the trader at horizon `T` have error within `1 / (T + 1)` of the infimum. The error is the larger of the loss in profit per tick and `D / T - ∑ r_{c_i}` |

## Main theorem and examples

| Written step | Status | Lean |
|---|---|---|
| Equal costs and all `k`-sets | proved | `fair_submarkets_synthesis` (`Main.lean`) |
| Sample values | proved | `sample_values` (`Samples.lean`). For each value one parameter `β` gives an upper bound (`curve_le`) and, by the tangent of `ψ_c`, a lower bound (`curve_mem_of_tangent`). Logarithms of rational numbers are bounded by partial sums of the series of `artanh` and a bound for the remainder (`log_ratio_bounds`) |
| Three stocks at cost `3/4` | proved | `three_stock_example` (`Main.lean`) |

## Section 11

Section 11 of the written proof relates it to known tools and describes numerical tests. It has no step to formalize. The Lean proof uses no computation outside the kernel.
