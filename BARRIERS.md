# Scope of the formalization

All 15 theorems of `Challenge.lean` are proved in the library. None of them assumes a published result
or an open problem.

## How the objects are represented

- A tick is an element of `ℤˣ`, which is `1` or `-1`. A law is a probability mass function on the
  finite type of all tick arrays with `n` rows and `T` columns.
- A trader is a function of the whole tick array whose position at a tick does not change when ticks
  at that time or later change. Positions are real numbers in `[-1, 1]`. The trader sees the past
  ticks of all stocks and may depend on the law.
- The cost includes the opening trade from `0` and the closing trade to `0`.
- `value`, `maxProfit`, `optimum`, `curve` and `maxDepth` are defined as suprema or infima. For
  nonnegative costs `value_limit` and `hindsight_level` show that `optimum` and `maxProfit` are
  attained maxima, the first for a family `K` of nonempty sets that covers all stocks. `maxDepth_spec`
  shows that `maxDepth c β` is an attained maximum for `c ≥ 0` and `β > 0`. `Sanity.lean` shows that
  `value` is the supremum of a set that is bounded above, for nonnegative costs, and that `curve c R`
  is the infimum of a nonempty set of nonnegative numbers, for `c ≥ 0` and `R ≥ 0`.

## Ranges that matter

- The number of stocks, the family `K` and the costs are fixed while the horizon `T` grows.
- The upper bounds in `fair_submarkets_synthesis`, `profit_bound`, `profit_bound_equal_costs` and
  `value_limit` hold at every horizon `T ≥ 1`. For the best value over fair laws and traders, in
  `fair_submarkets_synthesis` and `value_limit`, the bounds are sharp in the limit as `T → ∞`. The
  theorems give no rate of convergence.
- The best value is over fair laws and traders together. A particular fair law can offer less. Under
  independent fair coins, for example, the deficit is `0`, and `profit_bound` with `W_c(0) = 0` leaves
  no trader a positive expected profit.
- In `curve_small_information` the constant in the error may depend on the cost.

## What is not claimed

- The markets that come close to the optimum are shown to exist by counting arguments. The theorems do
  not describe one explicitly.
- Other tick sizes, other cost functions and other position limits are not covered.
- The theorems do not say how a trader could learn an unknown law.
