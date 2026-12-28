# Target statement

## Setting

Fix an integer n >= 1, costs c_1,...,c_n >= 0, and a family K of nonempty subsets of {1,...,n} whose union is {1,...,n}. Put kappa = max{|S| : S in K}. All are independent of T. `ln` is the natural logarithm, `log2` the binary one, H(.) is Shannon entropy in bits, and h2(p) = -p log2 p - (1-p) log2(1-p) with h2(0) = h2(1) = 0.

**Market.** For T >= 1, P_T is a law of X = (X_{i,t}), 1 <= i <= n, 1 <= t <= T, with X_{i,t} in {-1,+1}. Row i is the tick history of stock i and X_t = (X_{1,t},...,X_{n,t}). P_T is *K-fair* if for every S in K the array (X_{i,t}), i in S, 1 <= t <= T, is uniform on {-1,+1}^{|S|T}. It is *k-fair* if this holds with K the family of all k-element sets. Since K covers {1,...,n}, every single row of a K-fair market is uniform.

**Trading.** A position path is g = (g_1,...,g_T), g_t in [-1,1]^n, with g_0 = g_{T+1} = 0. Its profit is

  Pi(g,X) = sum_i Pi_i(g,X), Pi_i(g,X) = sum_{t=1}^{T} g_{i,t} X_{i,t} - c_i sum_{t=1}^{T+1} |g_{i,t} - g_{i,t-1}|.

A *trader* h is a family of functions h_t = h_t(X_1,...,X_{t-1}) with values in [-1,1]^n. It sees the ticks of all stocks strictly before t and may be designed with knowledge of P_T.

**Value.** V_T(K) is the supremum of E_{P_T}[Pi(h,X)] over all K-fair laws P_T and all traders h. When all costs equal c and K consists of all k-sets, write V_T(n,k,c).

## The one-stock curve

Let c >= 0 and beta > 0. Let M = M_c(beta) be the largest integer M >= 0 with

  sinh(beta (M - 2c)) <= M sinh(beta).

(It exists, and M >= m := floor(2c)+1.) For integers j > 2c put S_j = S_j(beta) = ln( sinh(beta(j-2c)) / (j sinh beta) ), so that S_M <= 0 < S_{M+1}. Define

  psi_c(beta) = S_{M+1}/M - S_M/(M+1),

  W_c(R) = inf_{beta > 0} ( R ln 2 + psi_c(beta) ) / beta, 0 <= R <= 1.

Put also r_c = h2(1/(m+1))/m and w_c = (2m-2c)/(m(m+1)), where m = floor(2c)+1. For c = 0 one has M = 1 for every beta and psi_0(beta) = ln cosh beta.

## Theorem

**A. (Finite-horizon profit bound, no error term.)** Let T >= 1, let P_T be any law whose n rows are each uniform on {-1,+1}^T, and let D = nT - H(P_T). For every trader h there are numbers R_1,...,R_n in [0,1] with sum_i R_i <= D/T and E[Pi_i(h,X)] <= T W_{c_i}(R_i) for every i. In particular, if all costs equal c, then

  E[Pi(h,X)] <= n T W_c( D/(nT) ).

**B. (Exact value.)** Let

  V* = max{ sum_i W_{c_i}(R_i) : 0 <= R_i <= 1, sum_i R_i <= n - kappa }.

Then V_T(K) <= T V* for every T >= 1, and V_T(K)/T -> V* as T -> infinity. So the limit depends on the family K only through the size of its largest member. For equal costs and all k-sets, 1 <= k <= n,

  V_T(n,k,c) <= n T W_c(1 - k/n) for every T, and lim_{T -> infinity} V_T(n,k,c)/(nT) = W_c(1 - k/n).

**C. (Shape of the curve.)**
1. psi_c is convex and continuously differentiable on (0,infinity). W_c is concave and continuous on [0,1], W_c(0) = 0, W_c is strictly increasing on [0,r_c], and W_c = w_c on [r_c,1].
2. For 0 < R < r_c there is beta > 0 with R ln 2 = beta psi_c'(beta) - psi_c(beta), and for each such beta, W_c(R) = psi_c'(beta).
3. If c > 0, then for each integer j >= m+1 the equation sinh(beta(j-2c)) = j sinh(beta) has exactly one root beta_j > 0. These satisfy beta_{m+1} > beta_{m+2} > ... -> 0, and M_c = m on (beta_{m+1},infinity), M_c = j on (beta_{j+1},beta_j] for j >= m+1. So every integer M >= m occurs.
4. For every fixed c >= 0, W_c(R) = sqrt(2 R ln 2) + O(R^{5/6}) as R -> 0+. The leading term does not depend on the cost.

**D. (Gap to hindsight.)** Let G_T = E[max_g Pi(g,X) - Pi(h,X)], the maximum being over all position paths, chosen with knowledge of the whole of X. For K-fair laws E[max_g Pi(g,X)] does not depend on the law, and divided by T it tends to sum_i w_{c_i}. Hence the infimum of G_T/T over K-fair laws and traders tends to

  sum_i w_{c_i} - V* >= 0,

and this limit is 0 if and only if sum_i r_{c_i} <= n - kappa. When it is 0, the smallest value of limsup_{T} (nT - H(P_T))/T over sequences of K-fair laws and traders with G_T = o(T) is sum_i r_{c_i}, and it is attained.

## Sample values

W_0(1/2) = 0.77994..., W_{1/4}(1/2) = 0.61164... (w = 3/4), W_{1/2}(1/3) = 0.45794... (w = 1/2), W_{3/4}(1/3) = 0.39316... (w = 5/12). Consider three stocks with every pair fair and a common trading cost of 3/4. At every horizon T ≥ 1, every trader under every such law earns at most 0.39317 in expectation per stock per tick. For every sufficiently large T, some such law and some trader give expected profit strictly greater than 0.39316 per stock per tick. Along every sequence of such laws, expected hindsight profit per stock per tick tends to 5/12.
