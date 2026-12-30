# The exact best profit from causal trading when every k of n stocks look like fair coins (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

There are `n` stocks. At every tick each stock moves by `1` or `-1`. In every group of `k` stocks the
full histories are independent fair coins, so only dependence across larger groups can be used. A
trader sees the past ticks of all stocks, holds a position in `[-1, 1]` in each, starts and ends
flat, and pays a cost `c ≥ 0` per unit traded. How much can the trader earn on average, if the market
and the trader are chosen together in the best way?

For fixed `1 ≤ k ≤ n` and `c`, this package proves that the best expected profit per stock and tick
tends to `W_c(1 - k/n)` as the horizon `T` grows. At every horizon `T ≥ 1` the total is at most
`n T W_c(1 - k/n)`. The function `W_c` is explicit and concave. For three stocks with every pair fair
and cost `3/4` the limit is about `0.393`, while a trader who sees the future earns about `0.417`.

## The curve

Let `c ≥ 0`, `β > 0` and `m = ⌊2c⌋ + 1`. The integer `M = M_c(β)` is the largest natural number with
`sinh(β(M - 2c)) ≤ M sinh β`. For integers `j > 2c` put `S_j = log(sinh(β(j - 2c)) / (j sinh β))`.
Then

- `ψ_c(β) = S_{M+1}/M - S_M/(M + 1)`,
- `W_c(R) = inf over β > 0 of (R log 2 + ψ_c(β))/β`, for `0 ≤ R ≤ 1`,
- `r_c = h₂(1/(m + 1))/m`, where `h₂` is the binary entropy in bits,
- `w_c = (2m - 2c)/(m(m + 1))`.

From the threshold `r_c` on, the curve equals `w_c`, the limiting profit per tick of a trader who sees
the future.

## Theorems

`Challenge.lean` states 15 theorems, and `comparator.json` lists all of them. The library proves each
one with no cited result assumed. It has no `sorry` and no `native_decide`, and the 15 proved theorems
use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The names below are in the
namespace `CausalTradingFairSubmarkets`.

A law is `K`-fair for a family `K` of sets of stocks if the histories of the stocks in each member of
`K` are jointly uniform, and `k`-fair if `K` consists of all sets of `k` stocks. The entropy deficit
of a law is `D = nT - H`, where `H` is its Shannon entropy in bits. The hindsight profit is the
largest profit of a position path chosen with knowledge of all ticks.

1. `fair_submarkets_synthesis` (`Main.lean`): Let 1 ≤ k ≤ n and let every stock have the same cost c ≥ 0. The value over all k-fair laws and all traders is at most n T W_c(1 - k/n) at every horizon T ≥ 1, and the value per stock and tick tends to W_c(1 - k/n) as T → ∞. The curve W_c is concave on [0, 1], W_c(0) = 0, and W_c(R) = w_c for r_c ≤ R ≤ 1. For 3 stocks with every pair fair and cost 3/4, the limit W_{3/4}(1/3) differs from 0.39316 by less than 10^(-5), and the expected hindsight profit per stock and tick tends to 5/12 under every sequence of such laws.
2. `maxDepth_spec` (`Depth.lean`): For c ≥ 0 and β > 0 there is a largest natural number M with sinh(β(M - 2c)) ≤ M sinh β, namely M_c(β). It is at least m = ⌊2c⌋ + 1, and S_M(β) ≤ 0 < S_{M+1}(β).
3. `psi_zero_cost` (`Depth.lean`): For every β > 0, M_0(β) = 1 and ψ_0(β) = log cosh β.
4. `profit_bound` (`Upper.lean`): Let T ≥ 1, let the costs c_i be nonnegative, and let every row of the law P be uniform. For every trader there are numbers R_i in [0, 1] with sum at most D/T, where D is the entropy deficit of P, such that the expected profit in each stock i is at most T W_{c_i}(R_i).
5. `profit_bound_equal_costs` (`Upper.lean`): Let n ≥ 1, T ≥ 1 and c ≥ 0, let every stock have cost c, and let every row of the law P be uniform. The expected total profit of every trader is at most n T W_c(D/(nT)), where D is the entropy deficit of P.
6. `value_limit` (`Value.lean`): Let the costs be nonnegative and let K be a family of nonempty sets that covers all stocks. Let V* be the largest total ∑ W_{c_i}(R_i) over R_i in [0, 1] with sum at most n - κ, where κ is the size of the largest member of K. This maximum is attained, the value over all K-fair laws and all traders is at most T V* at every horizon T ≥ 1, and the value divided by T tends to V* as T → ∞.
7. `curve_shape` (`Shape.lean`): For c ≥ 0 the function ψ_c is convex and continuously differentiable on (0, ∞), and 0 < r_c ≤ 1. The curve W_c is concave and continuous on [0, 1], W_c(0) = 0, W_c is strictly increasing on [0, r_c], and W_c = w_c on [r_c, 1].
8. `curve_parametric` (`Shape.lean`): For c ≥ 0 and 0 < R < r_c there is β > 0 with R log 2 = β ψ_c'(β) - ψ_c(β), and W_c(R) = ψ_c'(β) for every such β.
9. `maxDepth_breakpoints` (`Breakpoints.lean`): Let c > 0 and m = ⌊2c⌋ + 1. For every integer j ≥ m + 1 the equation sinh(β(j - 2c)) = j sinh β has exactly one root β_j > 0. The roots strictly decrease in j and tend to 0. M_c(β) = m for β > β_{m+1}, and M_c(β) = j for β_{j+1} < β ≤ β_j with j ≥ m + 1. Every integer from m on is a value of M_c.
10. `curve_small_information` (`SmallCurve.lean`): For every fixed c ≥ 0, W_c(R) = √(2 R log 2) + O(R^(5/6)) as R → 0 with R > 0. The constant in the error may depend on c.
11. `hindsight_level` (`Hindsight.lean`): Let the costs be nonnegative and let K be a family of nonempty sets that covers all stocks. The hindsight profit is a maximum over position paths. Its expectation is the same number A(T) under all K-fair laws with horizon T, and A(T)/T tends to ∑ w_{c_i}.
12. `hindsight_gap` (`Gap.lean`): Let the costs be nonnegative and let K be a family of nonempty sets that covers all stocks. The infimum of G_T/T over all K-fair laws and all traders, where G_T is the expected hindsight profit minus the expected profit of the trader, tends to ∑ w_{c_i} - V*. This limit is nonnegative, and it is 0 if and only if ∑ r_{c_i} ≤ n - κ, where κ is the size of the largest member of K.
13. `least_dependence` (`Gap.lean`): Let the costs be nonnegative, let K be a family of nonempty sets that covers all stocks, and suppose ∑ w_{c_i} - V* = 0. Among all sequences of K-fair laws and traders, one for each horizon T, with G_T = o(T), the smallest value of limsup D_T/T is ∑ r_{c_i}, where D_T is the entropy deficit of the law. It is attained.
14. `sample_values` (`Samples.lean`): W_0(1/2) lies in [0.77994, 0.77995), W_{1/4}(1/2) in [0.61164, 0.61165), W_{1/2}(1/3) in [0.45794, 0.45795) and W_{3/4}(1/3) in [0.39316, 0.39317). The hindsight levels are w_{1/4} = 3/4, w_{1/2} = 1/2 and w_{3/4} = 5/12.
15. `three_stock_example` (`Main.lean`): Three stocks, every pair fair, cost 3/4. At every horizon T ≥ 1 no trader averages more than 0.39317 per stock and tick under any such law. At all large horizons some such law and some trader average more than 0.39316. The expected hindsight profit per stock and tick tends to 5/12 under every sequence of such laws.

## Layout

- `Challenge.lean` holds the definitions and the 15 statements, with placeholder proofs.
- `Solution.lean` imports the library, which proves the same statements.
- `BARRIERS.md` describes the conventions and the limits of the formalization.
- `sources/` holds the written statement and proof, and a table that follows the written proof step by
  step and names the Lean theorem that proves or replaces each step.

The library is in the folder `CausalTradingFairSubmarkets`:

- `Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Market.lean`: facts on laws, expectations, the entropy deficit and profits.
- `Depth.lean`, `Breakpoints.lean`, `Pieces.lean`, `Small.lean`, `Shape.lean`, `SmallCurve.lean`: the one-stock curve.
- `Potential.lean`, `Average.lean`, `Cycles.lean`, `Upper.lean`: the profit bound at every horizon.
- `Mixture.lean`, `Process.lean`, `Strategy.lean`, `Typical.lean`, `Mass.lean`, `Cover.lean`, `Code.lean`: the optimal market for one stock and its code.
- `RandomMatrix.lean`, `Blocks.lean`, `Uniform.lean`, `CodedMarket.lean`, `Trader.lean`, `Achieve.lean`: fair markets for many stocks and their traders.
- `Value.lean`, `Hindsight.lean`, `Gap.lean`: the exact value, the hindsight level and the gap between them.
- `Samples.lean`, `Main.lean`: the numerical values and the main theorem.
- `Sanity.lean`: witnesses for the hypotheses and tests of the definitions.
- `Verify.lean`: prints the axioms of every public theorem of the library.

## Prior Work and Antecedents

- **Yonglong Li and Vincent Y. F. Tan**, *"On the Feed-Forward Rate-Distortion Function for Stationary and Ergodic Sources"* (https://doi.org/10.1109/ISIT45174.2021.9517875) — Stationary ergodic test channels for feed-forward coding. The market here supplies its own strategy indices.

- **Surbhi Rajput, Ashish Chiplunkar, and Rohit Vaish**, *"Trading Prophets: How to Trade Multiple Stocks Optimally"* (`https://arxiv.org/abs/2504.12823`) — Theorems 1.4 and 1.5 on trading several stocks whose prices are independent over time.
- **Rafał Łochowski**, *"On an Upper Gain Bound for Strategies with Constant and Proportional Number of Assets Traded"* (`https://qme.sggw.edu.pl/article/download/3605/3232`) — Equation (10): a pathwise bound on the gain by the truncated variation.
- **Ramji Venkataramanan and S. Sandeep Pradhan**, *"On Evaluating the Rate-Distortion Function of Sources with Feed-Forward and the Capacity of Channels with Feedback"* (`https://arxiv.org/abs/cs/0702009`) — Theorem 1 restates the rate-distortion formula of the article listed next, for one source and an external code index. It implies upper bounds of the same form as those in profit_bound, profit_bound_equal_costs and value_limit, with one concave curve per stock, which are proved again in Lean with the explicit curve. It gives neither the explicit curve at positive cost nor, without a market that carries the code indices, the limit in value_limit.
- **Ramji Venkataramanan and S. Sandeep Pradhan**, *"Source Coding With Feed-Forward: Rate-Distortion Theorems and Error Exponents for a General Source"* (`https://doi.org/10.1109/TIT.2007.896887`) — General theory of source coding when the decoder knows the past source samples. Its feed-forward rate-distortion formula implies upper bounds of the same form as those in profit_bound, profit_bound_equal_costs and the upper-bound part of value_limit, which are proved again in Lean with the explicit curve. The article was not opened; the formula is taken from its restatement as Theorem 1 of arXiv:cs/0702009.
- **Ramji Venkataramanan and S. Sandeep Pradhan**, *"On Computing the Feedback Capacity of Channels and the Feed-Forward Rate-Distortion Function of Sources"* (`https://doi.org/10.1109/TCOMM.2010.07.090115`) — Computation of feed-forward rate-distortion functions.
- **Iddo Naiss and Haim Permuter**, *"Computable Bounds for Rate Distortion with Feed-Forward for Stationary and Ergodic Sources"* (`https://arxiv.org/abs/1106.0895`) — Theorems 1 to 3: computable achievable rates that converge to the feed-forward rate distortion.
- **Osvaldo Simeone and Haim H. Permuter**, *"Source Coding When the Side Information May Be Delayed"* (`https://arxiv.org/abs/1109.1293`) — Source coding with delayed observations.
- **Dmytro Gavinsky and Pavel Pudlák**, *"On the Joint Entropy of d-Wise-Independent Variables"* (`https://arxiv.org/abs/1503.08154`) — Entropy bounds for variables whose small groups are independent.
- **Stefan Ankirchner, Steffen Dereich, and Peter Imkeller**, *"The Shannon information of filtrations and the additional logarithmic utility of insiders"* (`https://arxiv.org/abs/math/0503013`) — Extra logarithmic utility from additional information.
- **William Brown and Yikai Zhang**, *"Online Portfolio Selection with Adversarial Transaction Costs"* (`https://willcb.com/assets/pdfs/portfolios_old.pdf`) — Regret of online portfolios under transaction costs.
- **Kiseop Lee**, *"From statistical risk to trading regret under transaction costs"* (`https://arxiv.org/abs/2612.17402`) — Trading regret between a trader who knows the model parameter and one who estimates it.
- **Toshiyuki Hamasaki and Hidetoshi Nishimori**, *"Exact Ground-State Energies of the Random-Field Ising Chain and Ladder"* (`https://arxiv.org/abs/cond-mat/0403038`) — Equations (36) and (37) give a ground-state energy in which the hindsight level for one stock is implicit, with field magnitude 1, coupling equal to the cost and equal sign probabilities. This level is proved again in Lean in hindsight_level, which adds the levels of all stocks. How much past information attains it is not treated there.
- **Itai Benjamini, Gady Kozma, and Dan Romik**, *"Random walks with k-wise independent increments"* (`https://arxiv.org/abs/math/0405601`) — Random walks whose steps are independent only in small groups.
- **Nils Chr. Framstad**, *"On free lunches in random walk markets with short-sale constraints and small transaction costs, and weak convergence to Gaussian continuous-time processes"* (`https://arxiv.org/abs/1206.5756`) — Arbitrage with one risky asset under small transaction costs.
- **Rémy Chicheportiche and Jean-Philippe Bouchaud**, *"Some applications of first-passage ideas to finance"* (`https://arxiv.org/abs/1306.3110`) — Trading with a given predictor that must reach a threshold.
- **Yoram Singer**, *"Switching Portfolios"* (`https://arxiv.org/abs/1301.7413`) — A portfolio selection algorithm that tracks a changing market.
- **Francesco Cordoni, Alessio Sancetta, and Yuqian Zhao**, *"Dynamic Strategy Selection"* (`https://arxiv.org/abs/2307.04754`) — Estimated policies for switching between trading strategies.

## Verification

The package uses Lean `v4.35.0` and Mathlib `v4.35.0`.

```sh
lake exe cache get
lake build CausalTradingFairSubmarkets Challenge Solution
lake env lean CausalTradingFairSubmarkets/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/best-causal-profit-in-fair-submarkets

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
