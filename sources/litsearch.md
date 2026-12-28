# Search log

> This package omits the external script described here.

Claim: The exact best profit from causal trading when every k of n stocks look like fair coins
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-24T10:22:59Z | arxiv |  |  | all:"transaction costs" AND (all:"fair coins" OR all:"random walk" OR all:"hindsight") | 6 | 6 | records/20261224T102259Z-arxiv-all-transaction-costs-and-all-fair-coins.json |
| 2026-12-24T10:23:08Z | hexagon |  |  | optimal trading profit fair random walks transaction costs hindsight | 0 | 0 | records/20261224T102308Z-hexagon-optimal-trading-profit-fair-random-walks.json |
| 2026-12-24T10:23:10Z | datacite |  |  | Łochowski AND (conjecture OR truncated variation) | 26 | 10 | records/20261224T102310Z-datacite-ochowski-and-conjecture-or-truncated-var.json |
| 2026-12-24T10:23:17Z | oeis |  |  | random walk truncated variation | 0 | 0 | records/20261224T102317Z-oeis-random-walk-truncated-variation.json |
| 2026-12-24T10:23:18Z | scholar |  | novelty | "rate distortion" "feed-forward" switching costs binary source distortion with memory |  | 10 | records/20261224T102318Z-scholar-rate-distortion-feed-forward-switching-c.json |
| 2026-12-24T10:23:20Z | core |  | novelty | abstract:(k-wise AND independent) random walks prediction orthogonal arrays entropy | 0 | 0 | records/20261224T102320Z-core-k-wise-independent-random-walks-predicti.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | arXiv:2504.12823 | Trading Prophets: How to Trade Multiple Stocks Optimally | relative | possibly correlated across stocks for any given time step, but independent across time |
| C2 | web | https://qme.sggw.edu.pl/article/download/3605/3232 | On an Upper Gain Bound for Strategies with Constant and Proportional Number of Assets Traded | relative | constant transaction costs is the upward truncated variation of the process |
| C3 | web | arXiv:cs/0702009 | On Evaluating the Rate-Distortion Function of Sources with Feed-Forward and the Capacity of Channels with Feedback | relative | The investor makes an error either when she fails to predict a drop or when she falsely predicts a drop. |
| C4 | web | arXiv:1106.0895 | Computable Bounds for Rate Distortion with Feed-Forward for Stationary and Ergodic Sources | relative | We derive a sequence of achievable and computable rates that converge to the feed-forward rate distortion. |
| C5 | web | arXiv:1503.08154 | On the Joint Entropy of d-Wise-Independent Variables | relative | pairwise and three-wise independent balanced binary variables for infinitely many values of n |
| C6 | web | arXiv:math/0503013 | The Shannon information of filtrations and the additional logarithmic utility of insiders | relative | the insider has some fixed additional information during the entire trading interval |
| C7 | web | https://willcb.com/assets/pdfs/portfolios_old.pdf | Online Portfolio Selection with Adversarial Transaction Costs | relative | obtaining log-returns competitive with the best constant rebalanced portfolio in hindsight |
| C8 | web | arXiv:2612.17402 | From statistical risk to trading regret under transaction costs | relative | The informed trader knows the true model parameter, whereas the uninformed trader estimates it sequentially from the observed price process. |
| C9 | web | arXiv:cond-mat/0403038 | Exact Ground-State Energies of the Random-Field Ising Chain and Ladder | relative | We derive the exact ground-state energy of the one-dimensional Ising model in random fields |
| C10 | web | https://paperzz.com/doc/7097976/source-coding-with-feed-forward--rate | Source Coding With Feed-Forward: Rate-Distortion Theorems and Error Exponents for a General Source | relative | the decoder has knowledge of all previous source samples while reconstructing the present sample |
| C11 | scholar | doi:10.1109/TCOMM.2010.07.090115 | On Computing the Feedback Capacity of Channels and the Feed-Forward Rate-Distortion Function of Sources | relative | the structure of the distortion function for a chosen joint distribution to achieve the optimal feed-forward rate-distortion function |
| C12 | scholar | arXiv:1109.1293 | Source Coding When the Side Information May Be Delayed | relative | encoder is potentially uncertain about the delay with which measurements of the side information |
| C13 | scholar | https://ieeexplore.ieee.org/abstract/document/6283045/ | Source coding with delayed side information | relative | of a binaryalphabet source with Hamming distortion (Sec. V). |
| C14 | scholar | https://mast.queensu.ca/~communications/Papers/asoodeh-msc2012.pdf | Feed-Forward Rate Distortion Function and Markov Sources | relative | feed-forward rate distortion function for the first order asymmetric Markov source |
| C15 | scholar | https://mast.queensu.ca/~communications/Papers/FF-RDF-Markov-cwit13.pdf | An Achievability Proof for the Lossy Coding of Markov Sources with Feed-Forward | relative | we give an alternative proof of achievability for binary asymmetric Markov sources |
| C16 | web | arXiv:math/0405601 | Random walks with k-wise independent increments | relative | We construct examples of a random walk with pairwise-independent steps |
| C17 | web | https://drops.dagstuhl.de/storage/00lipics/lipics-vol145-approx-random2019/LIPIcs.APPROX-RANDOM.2019.63/LIPIcs.APPROX-RANDOM.2019.63.pdf | Pairwise Independent Random Walks Can Be Slightly Unbounded | relative | the expected maximum distance of a 4-wise independent random walk |
| C18 | arxiv | arXiv:1206.5756 | On free lunches in random walk markets with short-sale constraints and small transaction costs, and weak convergence to Gaussian continuous-time processes | relative | a safe and a single risky investment opportunity |
| C19 | arxiv | arXiv:1306.3110 | Some applications of first-passage ideas to finance | relative | the optimal strategy is to wait until the predictor reaches |
| C20 | arxiv | arXiv:1301.7413 | Switching Portfolios | relative | Bayesian portfolio selection algorithm that is able to track a changing market |
| C21 | arxiv | arXiv:2307.04754 | Dynamic Strategy Selection | relative | The optimal policy is estimated using a reinforcement learning algorithm |

## Unavailable

## Not searched
- Unindexed seminar notes, print-only monographs and material beyond the returned search pages were outside this screen. Some secondary hits were screened from abstracts or indexed passages only, including C13 and C14. All eight mandatory PDFs were accessible.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

**A. Information theory (operational coding equivalence is a search lead).** Each row is a uniform binary T-block. Reconstruct symbol t by a real a_t in [-1,1] using past source symbols and past symbols of other rows, delay one. Normalized distortion is 1 minus average signed correlation plus c/T times total variation including both zero boundaries. For every joint law with these marginals and every decoder the claim allocates R_i in [0,1] bits per symbol totaling at most n-H(X)/T, giving each expected distortion at least 1-W_ci(R_i). Under exact product projections on every specified set, the limiting minimum sum distortion is n minus the maximum sum W at budget n-kappa. An external encoder would require a separate realization argument.

**B. Probability and combinatorics (orthogonal arrays).** Optimize over weighted strength-k arrays with n columns and alphabet of size 2^T, entries read MSB first as fair signs. More generally require exactly uniform projections onto every set of a fixed cover K, largest size kappa. For each prefix depth t-1 assign n predictable weights in [-1,1] to the next signs and penalize absolute changes by fixed nonnegative c_i including entry and exit. The maximal expected sum per depth is bounded at every T by max sum W_ci(R_i) over unit intervals with sum at most n-kappa, with equality in the limit for every fixed cover. The unrestricted path score per depth tends to sum w_ci. Sublinear loss is possible exactly at budget at least sum r_ci, then the minimum limsup entropy deficit per depth equals sum r_ci.

Both translations retain the supplied hyperbolic breakpoints, plateau and small-rate expansion as tests of an explicit evaluation.

- A. Scholar query `"rate distortion" "feed-forward" switching costs binary source distortion with memory` returned ten records. C3–4 and C11–15 address feed-forward or delay. No explicit turnover curve surfaced.
- B. CORE query `"k-wise independent" random walks prediction orthogonal arrays entropy` returned zero after the engine rewrite recorded above. Web query `"k-wise independent" random walks predictable trading fair martingales` found C16–17 on steps within a walk. Web query `"orthogonal arrays" k-wise independent secret sharing uniform projections prediction causal` returned design background without a causal payoff.

## Initial PDF review

All eight supplied PDFs opened before keyword searches. The prophet ratio, truncated variation bound, two feed-forward variational results, d-wise entropy bounds, insider utility, constant portfolio regret and parameter learning comparisons each leave the explicit constrained causal optimum open. See Candidates for passages.

## Specialization checks

- C1, Theorems 1.4–1.5, allow contemporaneous correlations under intertemporal independence of price vectors. A holding cap and a competitive ratio do not specify the maximum additive profit from dependent histories.
- C2, equation (10) and following remark, bounds pathwise gain using truncated variation. For a unit long trade the round trip here costs 2c. That comparison concerns retrospective excursions and gives no predictable information budget.
- C3, Theorems 1–2 and equation (11), and C10–11 use directed information with an external message. The sufficient condition requires a chosen joint law satisfying a distortion identity. The stock example predicts drops of a bounded Markov price using Hamming loss on the current decision. Even with fair signs and binary decisions, twice the error rate accounts only for one minus correlation. The extra adjacent-decision cost and liquidation remain. The longer Michigan manuscript at https://web.eecs.umich.edu/~pradhanv/paper/ittrans07_1.pdf also specifies Hamming loss on p. 20.
- C4, Definition 1 and Theorems 1–3, allows bounded block distortion. Delay one and an iid fair source fit. Even granting an appropriate reconstruction alphabet and boundary convention, the minimum directed information per block is still to be evaluated. The code index is provided directly. There is no theorem realizing the indices jointly through past ticks while keeping every required projection exactly uniform. C12–15 concern delayed observations or Markov source coding, including Hamming examples. They give no such realization.
- C5 concerns entropy of independent subfamilies. Each variable in the target represents a whole T-bit word. A uniform largest projection already forces at least kappa T bits. An entropy lower bound alone gives no causal use of the remaining budget. C16–17 impose limited independence on increments within one walk, whereas every target row has fully independent increments.
- C6 studies extra logarithmic utility under filtration enlargement. C7 compares log returns with constant rebalancing. C8 compares learned and known parameters. None compares bounded additive positions with an unrestricted future-dependent path under exact marginal laws.
- C9, equations (36)–(37), is substantive prior work for D alone. Use field amplitude 1, q=0, p=r=1/2 and coupling J=c. For signs the change cost is c times one minus the adjacent spin product. Thus subtract c per bond from the negative ground energy and account for two endpoint charges of c per path. Real positions admit common uniform threshold rounding to signs preserving mean positions and expected absolute changes internally, with bounded endpoint discrepancy. The per-site comparison uses the symmetric limit in (37), interval index m−1 off integer 2c, and continuity at ties. This yields the hindsight level w_c. Zero cost is immediate. Ground-state energy does not measure how many bits of past information suffice to attain that level.
- C18 studies one-asset arbitrage, C19 a given predictor reaching a threshold, C20 Bayesian portfolio tracking and C21 estimated strategy selection. None optimizes the law under fair projections.

## Additional web searches

- `"truncated variation" simple symmetric random walk expected transaction costs` led back to C2 and Brownian analogues.
- `"random field Ising" Bernoulli ground state energy exact one dimensional discrete bimodal` located C9.
- `"feed-forward" rate distortion "distortion with memory" binary source switching costs` located C10.
- `"transaction costs" "rate-distortion" trading information prediction hindsight fair coins` and `"switching costs" "directed information" prediction binary rate distortion trading entropy` produced no direct match.
