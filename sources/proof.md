# Proof

> This package omits the external script described here.

Notation is that of `target.md`. Entropies and mutual informations written I, J, and H_e are in nats; H is in bits. Constants C, C', ... depend only on beta and c (never on T).

**Plan.** One stock is handled by a single family of positive functions F (Section 2). It gives an upper bound for every trader (Section 3) and, at the same time, the transition probabilities of an explicit optimal market (Section 4). Convex duality joins the two (Section 5). Sections 6 and 7 pass to n stocks. Sections 8 to 10 prove parts C and D. Section 12 proves the sample values and the three-stock example.

## 1. The integer M and an algebraic identity

Fix c >= 0, beta > 0. Let f(x) = sinh(beta(x-2c)) - x sinh(beta), x >= 0.

**Lemma 1.** {x >= 0 : f(x) <= 0} is an interval [0,x*] with 2c+1 <= x* < infinity. Hence M = M_c(beta) exists, M >= m = floor(2c)+1 > 2c, f(j) <= 0 for 0 <= j <= M, and f(M+1) > 0. If c > 0, f has at most one zero in (2c,infinity).

*Proof.* If x <= 2c then sinh(beta(x-2c)) <= 0 and f(x) <= 0. On [2c,infinity) f is strictly convex except for the point 2c, f(2c) = -2c sinh(beta) <= 0, and f -> infinity. If 2c <= x <= 2c+1, convexity of sinh on [0,beta] and sinh 0 = 0 give sinh(beta(x-2c)) <= (x-2c) sinh(beta) <= x sinh(beta). A convex function that is <= 0 at 2c is <= 0 exactly on an interval from 2c onwards. If c > 0 then f(2c) < 0, and a convex function negative at 2c has at most one zero to the right of 2c. QED

Put delta = M - 2c > 0. In terms of S_j: S_M <= 0 < S_{M+1}. Set Sh = sinh(beta(delta+1)) and

  kappa_U = (M+1) sinh(beta delta) / (M Sh), kappa_D = (M+1) sinh(beta) / Sh.

Then ln kappa_U = S_M - S_{M+1} and ln kappa_D = -S_{M+1}, so

  (M/(M+1)) ln kappa_U + (1/(M+1)) ln kappa_D = -(S_{M+1} - (M/(M+1)) S_M) = -M psi_c(beta).  (1.1)

(kappa_U, kappa_D are unrelated to the number kappa of the statement.)

## 2. Cycles and the functions F

**Cycles.** For a tick path x in {-1,+1}^T start with orientation s = +1 and depth d = 0. Reading tick x_t changes d to d' = d - s x_t. If d' = -1 the cycle ends with label U, s is kept and the depth is reset to 0. If d' = M the cycle ends with label D, s is reversed and the depth is reset to 0. Otherwise d = d' in {0,...,M-1} and the cycle continues. N_U and N_D count the completed cycles with each label.

**Lemma 2 (counts).** If x is uniform on {-1,+1}^T, then |E N_U - T/(M+1)| <= C and |E N_D - T/(M(M+1))| <= C.

*Proof.* Extend x by fair ticks. Cycles are i.i.d.; by gambler's ruin, a walk from 0 leaves at +1 (label U) with probability M/(M+1) and at -M (label D) with probability 1/(M+1), and the mean duration is 1*M = M. From depth d the mean remaining duration is (d+1)(M-d) <= (M+1)^2/4. Let N = N_U + N_D. N+1 is a stopping time for the sequence of cycles and N+1 <= T+1. By Wald, M E[N+1] is T plus the mean remaining duration of the cycle in progress (just begun if T ends a cycle), so |E[N+1] - T/M| <= (M+1)^2/(4M). Again by Wald the expected numbers of labels U and D among the first N+1 cycles are E[N+1] M/(M+1) and E[N+1]/(M+1); dropping the last cycle changes them by at most 1. QED

**The functions.** For o in {+1,-1} (a position relative to the orientation) and -1 <= d <= M let

  F_o(d) = [ ((M-d)/M) sinh(beta delta) e^{o beta (1+d-c)} + (d+1) sinh(beta) e^{-o beta (M-d-c)} ] / Sh.

**Lemma 3.**
(a) F_o(d) > 0 for -1 <= d <= M, and F_o(0) = e^{-o beta c}.
(b) F_o(-1) = kappa_U F_o(0) and F_o(M) = kappa_D F_{-o}(0).
(c) For 0 <= d <= M-1: F_o(d) = (1/2)[ e^{o beta} F_o(d-1) + e^{-o beta} F_o(d+1) ].
(d) For 0 <= d <= M-1: e^{-2 beta c} <= F_+(d)/F_-(d) <= e^{2 beta c}.

*Proof.* (a) Positivity is clear. At d = 0, since M - c = delta + c, F_o(0) Sh = e^{-o beta c}[ sinh(beta delta) e^{o beta} + sinh(beta) e^{-o beta delta} ], and the bracket is sinh(beta(delta+1)) for both signs.

(b) F_o(-1) = ((M+1)/M) sinh(beta delta) e^{-o beta c}/Sh and F_o(M) = (M+1) sinh(beta) e^{o beta c}/Sh.

(c) e^{-o beta d} F_o(d) = [ ((M-d)/M) sinh(beta delta) e^{o beta(1-c)} + (d+1) sinh(beta) e^{-o beta(M-c)} ]/Sh is affine in d.

(d) *Lower bound.* With M - 2c = delta,

  (Sh/2)( e^{beta c} F_+(d) - e^{-beta c} F_-(d) ) = ((M-d)/M) sinh(beta delta) sinh(beta(d+1)) - (d+1) sinh(beta) sinh(beta(delta-d)).

If d >= delta then sinh(beta(delta-d)) <= 0, so the right side is >= 0. If d < delta, convexity of sinh gives sinh(beta(d+1)) >= (d+1) sinh(beta) and sinh(beta(delta-d)) <= ((delta-d)/delta) sinh(beta delta) <= ((M-d)/M) sinh(beta delta), because delta <= M. So the right side is >= 0.

*Upper bound.* Similarly

  (Sh/2)( e^{beta c} F_-(d) - e^{-beta c} F_+(d) ) = (d+1) sinh(beta) sinh(beta(M-d)) - ((M-d)/M) sinh(beta delta) sinh(beta(d+1-2c)).

Let j = d+1 and i = M-d, both in {1,...,M}. If j <= 2c the subtracted term is <= 0. Otherwise f(j) <= 0 and f(M) <= 0 (Lemma 1) give sinh(beta(j-2c)) <= j sinh(beta) and sinh(beta delta) <= M sinh(beta), so the subtracted term is at most i sinh(beta) j sinh(beta) <= j sinh(beta) sinh(beta i). QED

For o, d with 0 <= d <= M-1 and a relative tick y in {+1,-1} define

  q(y | o,d) = e^{o beta y} F_o(d-y) / (2 F_o(d)).  (2.1)

By (a) and (c) this is a positive probability on {+1,-1}.

## 3. Upper bound for one stock

**Lemma 4.** On a finite probability space let G_0 c G_1 c ... c G_T be sigma-fields and x = (x_1,...,x_T) uniform on {-1,+1}^T with x_t G_t-measurable. Let h_t in [-1,1] be G_{t-1}-measurable, h_0 = h_{T+1} = 0, Pi = sum h_t x_t - c sum_{t=1}^{T+1} |h_t - h_{t-1}|, and J = sum_{t=1}^T ( ln 2 - H_e(x_t | G_{t-1}) ). Then for every beta > 0

  beta E Pi <= J + T psi_c(beta).

*Proof.* *Step 1: positions +-1.* Suppose first h_t = a_t in {+1,-1} for 1 <= t <= T. Before tick t let s be the orientation and d the depth, and o_t = s a_t. These are G_{t-1}-measurable, so q_t(x) := q(s x | o_t,d) is a G_{t-1}-measurable positive probability. Gibbs' inequality gives E ln(2 q_t(x_t)) <= ln 2 - H_e(x_t | G_{t-1}). Put phi_t = ln F_{o_t}(d). By (2.1),

  ln(2 q_t(x_t)) = beta a_t x_t + ln F_{o_t}(d - s x_t) - phi_t.

If tick t does not end a cycle, ln F_{o_t}(d - s x_t) is the value of ln F for the position a_t in the state after the tick. If it ends a cycle with label L, then by Lemma 3(b) it is ln kappa_L plus that value: after U the orientation is unchanged, and after D the relative position a_t becomes -o_t. If a_{t+1} differs from a_t, Lemma 3(d) says that changing the position raises ln F by at most 2 beta c. Hence, for t < T,

  ln(2 q_t(x_t)) >= beta a_t x_t + 1{label L at t} ln kappa_L + phi_{t+1} - phi_t - 2 beta c 1{a_{t+1} != a_t},

and for t = T the same holds with phi_{t+1} replaced by a value of ln F and no last term. Sum over t. Since Pi = sum a_t x_t - 2c #{t < T : a_{t+1} != a_t} - 2c,

  sum_t ln(2 q_t(x_t)) >= beta Pi + N_U ln kappa_U + N_D ln kappa_D - C.

Take expectations and use Lemma 2 and (1.1): J >= beta E Pi - T psi_c(beta) - C'.

*Step 2: general positions.* For u in (-1,1) let a^u_t = +1 if h_t > u and -1 otherwise, 1 <= t <= T. For u uniform on (-1,1), E_u a^u_t = h_t and E_u |a^u_t - a^u_{t-1}| = |h_t - h_{t-1}| for 2 <= t <= T, and the two end costs are at most 2c. So Pi <= E_u Pi(a^u) + 2c, and Step 1 for each u gives beta E Pi <= J + T psi_c(beta) + C''.

*Step 3: removing the constant.* Take N independent copies of the whole system one after the other, restarting h in each copy. This is a system of horizon NT with uniform ticks and information NJ. Its expected profit is at least N E Pi, because at a join |v - w| <= |v| + |w|. Step 2 gives beta N E Pi <= NJ + NT psi_c(beta) + C'' with the same C''. Divide by N and let N -> infinity. QED

Since Lemma 4 holds for all beta, and 0 <= J <= T ln 2,

  E Pi <= T W_c( J/(T ln 2) ).  (3.1)

## 4. A market that attains the bound

A *strategy* sigma on L ticks is a causal map from tick histories of one stock to positions: h_t = sigma_t(x_1,...,x_{t-1}) in {+1,-1} for t <= L. The set of strategies is finite. Write Pi(sigma,x) for the profit, including both end costs.

**Lemma 5.** For every beta > 0 and L >= 1 there are a random strategy sigma and a uniform x on {-1,+1}^L, on one space, with

  beta E Pi(sigma,x) - I(sigma;x) >= L psi_c(beta) - C.

*Proof.* Let tau = (M coth(beta delta) - coth(beta))/(M+1) and nu = (1+tau)/2.

*Claim 1: |tau| < 1 and tau <= tanh(beta delta/2), i.e. nu <= (1-nu) e^{beta delta}.* Since coth y + 1 = e^y/sinh y and coth y - 1 = e^{-y}/sinh y,

  (M+1)(tau+1) = M(coth(beta delta)+1) - (coth(beta)-1) = M e^{beta delta}/sinh(beta delta) - e^{-beta}/sinh(beta).

As sinh(beta delta) <= M sinh(beta), this is at least (e^{beta delta} - e^{-beta})/sinh(beta) > 0. Next, coth y - tanh(y/2) = 1/sinh y, so tau <= tanh(beta delta/2) is equivalent to M/sinh(beta delta) <= coth(beta) + tanh(beta delta/2) = coth(beta) + coth(beta delta) - 1/sinh(beta delta), i.e. to (M+1)/sinh(beta delta) <= sinh(beta(delta+1))/(sinh(beta) sinh(beta delta)), i.e. to (M+1) sinh(beta) <= sinh(beta(M+1-2c)). This is f(M+1) >= 0, true by Lemma 1.

*Claim 2.* nu e^{beta} kappa_U + (1-nu) e^{-beta} kappa_U = 1 and nu e^{-beta delta} kappa_D + (1-nu) e^{beta delta} kappa_D = 1. Indeed, expanding Sh, 1/kappa_U = (M/(M+1))(cosh(beta) + coth(beta delta) sinh(beta)) = cosh(beta) + tau sinh(beta), and 1/kappa_D = (1/(M+1))(coth(beta) sinh(beta delta) + cosh(beta delta)) = cosh(beta delta) - tau sinh(beta delta).

*The process.* Run cycles as in Section 2. In the first cycle the relative position o is +1 with probability nu and -1 otherwise. The position is held through each cycle. While the state is (o,d), the next relative tick is y with probability q(y | o,d). When a cycle ends with label L, compute the relative position o' of the held position in the new orientation (o' = o after U, o' = -o after D). If o' = -1 do not trade. If o' = +1, switch to relative position -1 with probability 1 - nu/p_L, where

  p_U = nu e^{beta} kappa_U, p_D = (1-nu) e^{beta delta} kappa_D.

These are legitimate: p_U >= nu, because by Claim 2 a weighted mean of e^{beta}kappa_U and e^{-beta}kappa_U is 1, so the larger is >= 1. And p_D >= nu: by Claim 2 this says 1 - nu e^{-beta delta} kappa_D >= nu, i.e. nu e^{-beta delta} <= (1-nu)/kappa_D = (1-nu)( nu e^{-beta delta} + (1-nu) e^{beta delta} ), i.e. nu^2 e^{-beta delta} <= (1-nu)^2 e^{beta delta}, which is Claim 1.

*The ticks are uniform.* We show: given the ticks up to the start of a cycle, o = +1 has probability nu, and the ticks of the cycle are fair. For the first cycle the first statement holds by definition. Assume the first statement at the start of some cycle. Given o, the likelihood ratio of the ticks of the cycle to fair ticks telescopes by (2.1): it equals Lambda_o = e^{o beta (relative sum)} F_o(d)/F_o(0) at depth d inside the cycle, and at the end, by Lemma 3, e^{o beta} kappa_U for label U and e^{-o beta M} kappa_D F_{-o}(0)/F_o(0) = e^{-o beta delta} kappa_D for label D. By Claim 2 the mixture nu Lambda_+ + (1-nu) Lambda_- equals 1 at the end of the cycle. Under fair ticks Lambda_o is a bounded martingale and the cycle ends almost surely, so the mixture is 1 at every time in the cycle: the ticks are fair given the past ticks. By Bayes' rule, after label L the probability of o' = +1 given all ticks so far is p_L, and after the trading step it is p_L * nu/p_L = nu. The induction continues, and x is uniform on {-1,+1}^L when the process is stopped at time L.

*Strategy form.* Let the initial choice and the trading decisions be made with auxiliary variables omega that are drawn in advance, independent of each other and of the variables that generate the ticks. Then omega determines a strategy sigma (finitely many are possible), the held position is sigma_t(x_1,...,x_{t-1}), and given sigma and x_1,...,x_{t-1} the relative tick has law q(. | o_t,d). So

  I(sigma;x) = sum_t ( ln 2 - H_e(x_t | sigma,x_1,...,x_{t-1}) ) = E sum_t ln( 2 q(y_t | o_t,d_t) ).

*Computation.* Use the notation of Lemma 4, Step 1, with L in place of T: a_t = sigma_t(x_1,...,x_{t-1}) is the position held at tick t, o_t the relative position, d_t the depth before tick t, y_t the relative tick and phi_t = ln F_{o_t}(d_t). Put lambda_t = ln kappa_U or ln kappa_D if tick t ends a cycle with label U or D, and lambda_t = 0 otherwise. Let Phi be the value of ln F for the position a_L in the state after tick L (with the depth reset if this tick ends a cycle). The profit Pi(sigma,x) closes the position after tick L, so a switch that the process would make at that time is not carried out and does not enter Phi. For t < L a switch happens only at depth 0 and from relative position +1 to -1. Since F_-(0) = e^{2 beta c} F_+(0) by Lemma 3(a), it raises ln F by exactly 2 beta c. So the switching inequality of Lemma 4, Step 1, is an equality here: for t < L,

  ln(2 q(y_t | o_t,d_t)) = beta a_t x_t + lambda_t + phi_{t+1} - phi_t - 2 beta c 1{a_{t+1} != a_t},

and ln(2 q(y_L | o_L,d_L)) = beta a_L x_L + lambda_L + Phi - phi_L. Sum over t and use Pi(sigma,x) = sum a_t x_t - 2c #{t < L : a_{t+1} != a_t} - 2c:

  sum_t ln(2 q(y_t | o_t,d_t)) = beta ( Pi(sigma,x) + 2c ) + N_U ln kappa_U + N_D ln kappa_D + Phi - phi_1.  (4.1)

This holds for every realization. The last difference depends on the realization and need not be constant. For example, let c = 1/2, beta = ln 16, L = 1 and x_1 = -1. Then M = 2, no cycle ends, and e^{Phi - phi_1} is 2080/257 for o_1 = +1 and 1025/8224 for o_1 = -1. But Phi and phi_1 are both among the finitely many numbers ln F_o(d), o = +-1, 0 <= d <= M-1, so |Phi - phi_1| <= C with C independent of L.

Gibbs' inequality is an equality here as well, because q(. | o_t,d_t) is the conditional law of y_t given sigma and x_1,...,x_{t-1}; this is the formula for I(sigma;x) above. Take expectations in (4.1). As x is uniform, Lemma 2 and (1.1) give E N_U ln kappa_U + E N_D ln kappa_D = -L psi_c(beta) + O(1), with a bound that depends only on beta and c. So I(sigma;x) = beta E Pi(sigma,x) - L psi_c(beta) + O(1), which gives the claim. QED

## 5. Duality

For R >= 0 let omega(R) be the supremum of E Pi(sigma,x)/L over all L >= 1 and all pairs (sigma,x) with x uniform on {-1,+1}^L, sigma a random strategy (now allowing positions in {-1,0,+1}) and I(sigma;x) <= R L ln 2.

**Lemma 6.** omega is nondecreasing and concave, 0 <= omega <= 1, omega(R) = W_c(R) for R > 0, and for every beta > 0

  psi_c(beta) = sup_{R >= 0} ( beta omega(R) - R ln 2 ).  (5.1)

In particular psi_c is convex.

*Proof.* The flat strategy gives omega >= 0. Placing independent copies of two pairs one after the other in rational proportions gives omega(lambda R + (1-lambda)R') >= lambda omega(R) + (1-lambda) omega(R') for rational lambda. A bounded nondecreasing function with this property is concave on [0,infinity): it is continuous on (0,infinity), and the inequality extends to real lambda by monotonicity at 0.

Apply Lemma 4 with G_t generated by sigma and x_1,...,x_t; then J = I(sigma;x), so beta omega(R) - R ln 2 <= psi_c(beta) for all R. By Lemma 5, with R = I(sigma;x)/(L ln 2), sup_R (beta omega(R) - R ln 2) >= psi_c(beta) - C/L for every L. This is (5.1), and convexity follows as a supremum of affine functions.

From (5.1), omega(R) <= W_c(R). Let R > 0 and let g >= 0 satisfy omega(R') <= omega(R) + g (R'-R) ln 2 for all R' >= 0. If g > 0, take beta = 1/g: then beta omega(R') - R' ln 2 <= beta omega(R) - R ln 2, so psi_c(beta) = beta omega(R) - R ln 2 and W_c(R) <= (R ln 2 + psi_c(beta))/beta = omega(R). If g = 0, then omega <= omega(R) everywhere, psi_c(beta) <= beta omega(R), and W_c(R) <= R ln 2/beta + omega(R) for all beta; let beta -> infinity. QED

(W_c is defined in the statement for R in [0,1]; here the same formula is used for all R >= 0.)

## 6. Part A, and the upper bound in part B

Let every row of P_T be uniform, let h be a trader, and F_t the sigma-field of X_1,...,X_t. Put D_i = sum_t ( 1 - H(X_{i,t} | F_{t-1}) ) in [0,T]. By the chain rule and subadditivity,

  D = nT - H(P_T) = sum_t ( n - H(X_t | F_{t-1}) ) >= sum_i D_i.

Lemma 4 with G_t = F_t and x = X_i, that is (3.1), gives E Pi_i(h,X) <= T W_{c_i}(D_i/T). So R_i = D_i/T proves the first claim of A. For equal costs use that W_c, an infimum of increasing affine functions, is concave and nondecreasing. This proves **part A**.

If P_T is K-fair and S in K has |S| = kappa, then H(P_T) >= H((X_i)_{i in S}) = kappa T, so D <= (n-kappa)T, and A gives E Pi(h,X) <= T V*. The maximum in V* exists since W_c is continuous (Section 8). For equal costs concavity gives V* = n W_c(1-kappa/n): the constant choice R_i = 1-kappa/n is optimal.

## 7. The lower bound in part B

If kappa = n then V* = sum_i W_{c_i}(0) = 0 (Section 8), and h = 0 gives V_T >= 0. Let kappa < n. Fix R_i in [0,1) with sum_i R_i < n - kappa. By continuity and concavity of the W_{c_i}, such vectors approach V* (shrink an optimal vector by a factor below 1, and note that W_{c_i}(0) = 0 <= omega_i(0), where omega_i is the function of Section 5 for cost c_i). So it suffices to show

  liminf_T V_T(K)/T >= sum_i omega_i(R_i).  (7.1)

Let 0 < eps < 1 be so small that R_i + eps < 1 for all i and sum_i R_i + n eps < n - kappa.

**Codebooks.** For each i choose L_i and a pair (sigma,x) on L_i ticks with I(sigma;x) <= R_i L_i ln 2 and E Pi_i(sigma,x) >= L_i( omega_i(R_i) - eps ). Treat x as one letter of an i.i.d. source with alphabet {-1,+1}^{L_i}, and strategies as reproduction letters with payoff Pi_i(sigma,x). By Shannon's rate-distortion theorem for finite alphabets, for every large common multiple b of the L_i there are a list of at most 2^{ceil(b(R_i+eps))} strings of b/L_i strategies and an assignment of a string to each path y in {-1,+1}^b such that the mean payoff over uniform y is at least b( omega_i(R_i) - 2 eps ). A string of strategies, played one after the other, is a causal strategy on b ticks; joining the pieces does not lower the profit, since |v-w| <= |v|+|w|.

**Bins.** Let a_i = ceil(b(R_i+eps)) + ceil(log2 b), which is < b for large b. For each string, cut the set of paths assigned to it into as many sets of size exactly 2^{b-a_i} as possible. Pool the leftover paths of all strings; their number is a multiple of 2^{b-a_i}, and we cut the pool into sets of this size too. The pool contains fewer than 2^{ceil(b(R_i+eps))} 2^{b-a_i} <= 2^b/b paths. We get 2^{a_i} bins and, after numbering, a bijection

  y = theta_i(w,u), w in F_2^{a_i} (bin index), u in F_2^{b-a_i} (rank in the bin).

A trader who knows w before the block plays the string common to the bin, or stays flat if the bin is from the pool. Since a payoff is at most b, for uniform y the mean profit is at least b( omega_i(R_i) - 2 eps ) - 1.  (7.2)

**Matrix.** We want a matrix Q over F_2 with row blocks of a_1,...,a_n rows and column blocks of b-a_1,...,b-a_n columns such that for every S in K the submatrix Q[S,S^c] (row blocks in S, column blocks outside S) has full row rank. Take Q uniformly random. A fixed nonzero combination of the rows of Q[S,S^c] vanishes with probability 2^{-(columns)}, so full row rank fails with probability less than 2^e with

  e = sum_{i in S} a_i - sum_{i not in S} (b-a_i) = sum_{i=1}^n a_i - (n-|S|) b <= b( sum_i R_i + n eps - (n-kappa) ) + n(2+log2 b).

The set S enters only through |S| <= kappa. The bound tends to -infinity, so for large b the union bound over the at most 2^n sets S gives such a Q. (If S = {1,...,n} were in K then kappa = n, which is excluded.) Fix b and Q.

**Market.** Let T >= b, N = floor(T/b). Let the ranks U_j = (U_{j,1},...,U_{j,n}), 1 <= j <= N, U_{j,i} in F_2^{b-a_i}, be independent and uniform, and let Z_1 = (Z_{1,i})_i, Z_{1,i} in F_2^{a_i}, be uniform and independent of them. Put Z_{j+1} = Q U_j for j < N. In block j, ticks (j-1)b+1,...,jb, stock i follows theta_i(Z_{j,i},U_{j,i}). The last T-Nb ticks are fair and independent of everything.

*K-fairness.* Let S in K. As the theta_i are bijections, we need that (Z_{j,S},U_{j,S})_{j <= N} is uniform. Z_{1,S} is uniform and independent of the ranks. For j < N, Z_{j+1,S} = Q[S,S] U_{j,S} + Q[S,S^c] U_{j,S^c}. Given Z_{1,S} and all U_{j,S}, the vectors U_{j,S^c}, j < N, are independent and uniform and Q[S,S^c] is onto. So the Z_{j+1,S}, j < N, are independent and uniform given this conditioning. This is the claim.

*Trader.* Stay flat in block 1 and in the last T-Nb ticks. At the start of block j+1 the ticks of block j are known for all stocks. They determine U_j, hence Z_{j+1} = Q U_j, hence the bin of each stock in block j+1. Play as described before (7.2). Each block path is uniform for each stock, because K covers {1,...,n}. Joining blocks does not lower the profit, so

  V_T(K) >= (N-1) sum_i [ b( omega_i(R_i) - 2 eps ) - 1 ].

Divide by T and let T -> infinity, then b -> infinity along admissible values, then eps -> 0. This is (7.1), and **part B** is proved given the facts on W_c from Section 8 (continuity and W_c(0) = 0).

*Entropy.* The variables Z_1, U_1,...,U_N and the final ticks are uniform bits that determine X and are determined by it. So

  nT - H(P_T) = (N-1) sum_i a_i.  (7.3)

## 8. The shape of the curve: parts C1, C2, C3

**C3.** Let c > 0, j >= m+1 an integer, and a = j-2c > 1. The derivative of S_j in beta is a coth(a beta) - coth(beta), which is positive since y coth y is strictly increasing on (0,infinity). As beta -> 0, S_j -> ln((j-2c)/j) < 0; as beta -> infinity, S_j -> infinity. So S_j has exactly one zero beta_j, S_j <= 0 iff beta <= beta_j. By Lemma 1, S_j and S_{j+1} do not vanish together, and S_j(beta) = 0 implies S_{j+1}(beta) > 0. So beta_{j+1} < beta_j. If the limit of beta_j were some beta' > 0, then S_j(beta') <= 0 for all j, impossible because x* is finite. So beta_j -> 0, and M_c(beta) = max{ j : S_j(beta) <= 0 } (or m) is as stated. For c = 0: f is strictly convex on [0,infinity) with f(0) = f(1) = 0, so M = 1, S_1 = 0, S_2 = ln cosh(beta) and psi_0 = ln cosh(beta).

**Continuous differentiability.** For M >= m let psi_M^#(beta) = S_{M+1}/M - S_M/(M+1), a smooth function of beta. On (beta_{j+1},beta_j) and on (beta_{m+1},infinity) psi_c is psi_M^# with M = j or m. At beta_j, j >= m+1, the function changes from psi_j^# on the left (including beta_j) to psi_{j-1}^# on the right. The identity sinh(A+B) sinh(A-B) = sinh^2 A - sinh^2 B with A = beta(j-2c), B = beta gives

  (j^2-1) e^{S_{j-1}+S_{j+1}} = j^2 e^{2 S_j} - 1.  (8.1)

At beta_j, S_j = 0, so S_{j-1} + S_{j+1} = 0; differentiating (8.1) at beta_j gives (j^2-1)(S_{j-1}'+S_{j+1}') = 2 j^2 S_j'. Now

  psi_{j-1}^# - psi_j^# = S_j/(j-1) - S_{j-1}/j - S_{j+1}/j + S_j/(j+1) = (2j/(j^2-1)) S_j - (S_{j-1}+S_{j+1})/j,

and both this function and its derivative vanish at beta_j. So psi_c is continuously differentiable. It is convex by Lemma 6.

**Behaviour at infinity.** For beta > beta_{m+1} (all beta if c = 0) M = m. Insert ln sinh y = y - ln 2 + ln(1-e^{-2y}) into psi_c = psi_m^#. The coefficient of beta is (m+1-2c)/m - (m-2c)/(m+1) - 1/(m(m+1)) = (2m-2c)/(m(m+1)) = w_c. The ln 2 terms cancel. The remaining constant is -ln(m+1)/m + ln(m)/(m+1) = -[ (m+1) ln(m+1) - m ln m ]/(m(m+1)) = -r_c ln 2. So

  psi_c(beta) = w_c beta - r_c ln 2 + eta(beta), with eta and eta' exponentially small as beta -> infinity.  (8.2)

By convexity eta >= 0 (a convex function with limit 0 at infinity is nonnegative and nonincreasing).

**Behaviour at zero.** Section 9 shows psi_c(beta) = beta^2/2 + O(beta^{8/3}) as beta -> 0. So psi_c(beta)/beta -> 0. Since psi_c >= 0 by (5.1) with R = 0, W_c(0) = inf psi_c(beta)/beta = 0.

**C1.** W_c is an infimum of increasing affine functions of R, hence concave and nondecreasing; it is finite and concave on [0,infinity), so it is continuous on (0,infinity). It is upper semicontinuous and nonnegative with W_c(0) = 0, so it is continuous at 0 as well. By (8.2), (R ln 2 + psi_c(beta))/beta = w_c + ((R-r_c) ln 2 + eta(beta))/beta. If R >= r_c this is >= w_c, with limit w_c as beta -> infinity, so W_c(R) = w_c. If R < r_c it is < w_c for large beta, so W_c(R) < w_c. A concave nondecreasing function that reaches its maximum first at r_c is strictly increasing on [0,r_c].

**C2.** Let rho(beta) = beta psi_c'(beta) - psi_c(beta). It is continuous, and nondecreasing because psi_c is convex. By (8.2) it tends to r_c ln 2 at infinity. Convexity and psi_c(0+) = 0 give 0 <= rho(beta) <= beta psi_c'(beta) <= psi_c(2 beta) -> 0 as beta -> 0. So for 0 < R < r_c some beta has rho(beta) = R ln 2. The derivative of b -> (R ln 2 + psi_c(b))/b is (rho(b) - R ln 2)/b^2, which is <= 0 for b < beta and >= 0 for b > beta. So the infimum is attained at any such beta, and equals (R ln 2 + psi_c(beta))/beta = psi_c'(beta). QED

## 9. Small information: part C4

**Lemma 7.** psi_c(beta) = beta^2/2 + O(beta^{8/3}) as beta -> 0, for fixed c >= 0.

*Proof.* For c = 0, psi_0 = ln cosh(beta) = beta^2/2 + O(beta^4). Let c > 0. For 0 <= y <= 1 we have y + y^3/6 <= sinh y <= y + y^3/5.

*Size of M.* If 2c < j <= 1/beta and beta^2 j^3 <= 10 c, then sinh(beta(j-2c)) <= beta(j-2c) + (beta j)^3/5 <= beta j <= j sinh(beta), so j <= M. Hence M >= C_1 beta^{-2/3} for small beta, with C_1 > 0. Conversely let u = M-2c. From f(M) <= 0, beta u + (beta u)^3/6 <= M(beta + beta^3/5), so beta^2( u^3/6 - M/5 ) <= 2c. For small beta M is large, u >= M/2 and u^3/6 - M/5 >= M^3/96, so M^3 <= 192 c/beta^2. Thus M is of exact order beta^{-2/3}, and beta M -> 0.

*Expansion.* Let G(y) = ln(sinh(y)/y) = y^2/6 + O(y^4), G'(y) = y/3 + O(y^3) on (0,1]. For real x > 2c put A(x) = x[ G(beta(x-2c)) + ln(1-2c/x) - G(beta) ], so A(j) = j S_j. Then

  M(M+1) psi_c(beta) = (M+1) S_{M+1} - M S_M = A'(xi) for some xi in (M,M+1).

Here A'(x) = G(beta(x-2c)) + x beta G'(beta(x-2c)) + [ ln(1-2c/x) + (2c/x)/(1-2c/x) ] - G(beta). The square bracket is O(x^{-2}). So

  A'(x) = beta^2 (x-2c)^2/6 + beta^2 x(x-2c)/3 + O(beta^4 x^4) + O(x^{-2}) + O(beta^2) = beta^2 x^2/2 + O(beta^2 x) + O(beta^4 x^4) + O(x^{-2}).

Divide by M(M+1), with x = xi and M of order beta^{-2/3}: the errors are O(beta^2/M), O(beta^4 M^2) and O(M^{-4}), all O(beta^{8/3}). QED

*Proof of C4.* Let s = sqrt(2 R ln 2), so R ln 2 = s^2/2. Taking beta = s, W_c(R) <= (s^2/2 + s^2/2 + O(s^{8/3}))/s = s + O(s^{5/3}). For the lower bound let C_2 and beta_0 be such that psi_c(beta) >= beta^2/2 - C_2 beta^{8/3} and C_2 beta^{5/3} <= beta/4 for beta <= beta_0.
 - If beta <= min(4s,beta_0): (s^2/2 + psi_c(beta))/beta >= s^2/(2 beta) + beta/2 - C_2 beta^{5/3} >= s - C_2 (4s)^{5/3}.
 - If 4s < beta <= beta_0: the quotient is at least beta/2 - C_2 beta^{5/3} >= beta/4 > s.
 - If beta > beta_0: psi_c(beta)/beta is nondecreasing (psi_c is convex and psi_c(0+) = 0), so the quotient is at least psi_c(beta_0)/beta_0 >= beta_0/4, which exceeds s for small s.

So W_c(R) = s + O(s^{5/3}) = sqrt(2 R ln 2) + O(R^{5/6}). QED

## 10. Hindsight: part D

**Lemma 8.** If x is uniform on {-1,+1}^T, then B_T := E[max_g Pi(g,x)] for one stock of cost c satisfies B_T/T -> w_c.

*Proof.* *Upper bound.* Let Y_0 = c, Y_t = min(c,max(-c,Y_{t-1}+x_t)), e_t = x_t - (Y_t - Y_{t-1}). For a path g with zero ends, summation by parts gives sum g_t (Y_t - Y_{t-1}) = -sum_{t=1}^{T+1} Y_{t-1}(g_t - g_{t-1}) <= c sum |g_t - g_{t-1}|. So Pi(g,x) <= sum g_t e_t <= sum |e_t|. Now use the cycles of Section 2 with m in place of M. Inside a cycle of orientation s one has Y = s(c-d), by induction: for 0 <= d <= m-1 <= 2c this value lies in [-c,c] and no clipping occurs; at label U the unclipped value s(c+1) is clipped to sc, |e| = 1; at label D the unclipped value s(c-m) is clipped to -sc, |e| = m-2c, and the new orientation is -s. By Lemma 2 (with m) E sum |e_t| = T/(m+1) + (m-2c) T/(m(m+1)) + O(1) = T w_c + O(1).

*Lower bound.* B_T depends only on the law of x. For n >= 2 and equal costs c, part B with k = 1 gives laws with uniform rows and traders with total profit at least nT( W_c(1-1/n) - o(1) ), and this is at most n B_T. So liminf B_T/T >= W_c(1-1/n) for every n, and W_c(1-1/n) -> W_c(1) = w_c. QED

The profit is a sum over stocks and so is the hindsight maximum. So under any K-fair law E[max_g Pi(g,X)] is the sum over i of B_T for cost c_i, which does not depend on the law, and divided by T it tends to sum_i w_{c_i}. Hence the infimum of G_T/T equals this expectation over T minus V_T(K)/T, which tends to sum_i w_{c_i} - V* by part B. It is >= 0 since W_{c_i} <= w_{c_i}.

By C1, sum_i W_{c_i}(R_i) = sum_i w_{c_i} iff R_i >= r_{c_i} for all i. Since r_{c_i} <= 1, a feasible vector with this property exists iff sum_i r_{c_i} <= n-kappa.

**Least dependence.** Assume sum_i r_{c_i} <= n-kappa.

*Lower bound.* Let K-fair laws and traders satisfy G_T = o(T). By part A there are R_i(T) in [0,1] with sum_i R_i(T) <= (nT-H(P_T))/T and sum_i W_{c_i}(R_i(T)) >= sum_i w_{c_i} - o(1). Every limit point (R_i) has W_{c_i}(R_i) = w_{c_i}, so R_i >= r_{c_i}. Hence liminf (nT-H(P_T))/T >= sum_i r_{c_i}.

*Attainment.* If sum_i r_{c_i} = n-kappa, take for each T a pair (P_T,h) with E Pi >= V_T(K) - 1. Then G_T = o(T), and (nT-H(P_T))/T <= n-kappa = sum_i r_{c_i} by K-fairness. If sum_i r_{c_i} < n-kappa and all r_{c_i} < 1, use Section 7 with R_i = r_{c_i}: for each eps the construction gives, by (7.3), limsup (nT-H(P_T))/T <= sum_i a_i/b <= sum_i r_{c_i} + n eps + n(2+log2 b)/b, and regret at most (o(1) + 3n eps + n/b) T. Let eps -> 0 and b -> infinity slowly with T, i.e. use the parameters of stage v for T_v <= T < T_{v+1} with T_v increasing fast enough. If some r_{c_i} = 1 (that is, c_i < 1/2), the same works with R_i = 1 for these i after one change: put a_i = b, a single path in each bin and no ranks for stock i. The matrix condition then reads sum_i a_i - (n-|S|) b -> -infinity, which still holds, as does the rest of Section 7; the trader then knows the block path of stock i in advance and plays the hindsight optimum of the block, whose mean is B_b >= b( w_{c_i} - o(1) ) by Lemma 8. This proves **part D**. QED

## 11. Relation to known tools, and what the external script checks

The one-stock problem of Section 5 is a rate-distortion problem in which the decoder also sees the past source letters ("feed-forward"; general formulas are in Venkataramanan and Pradhan, arXiv:cs/0702009). The proof uses only Shannon's classical theorem for finite alphabets, in Section 7. The random-matrix step is a standard counting argument.

Sections 1 to 10 do not rely on computation. Section 12 uses the logarithms of fifteen integers to ten decimals; they can be recomputed by hand from the series given there, and the external script proves them, and the inequalities (12.2) that follow from them, in rational arithmetic.

The other parts of the external script test finite instances and are not used in the proof. In exact rational arithmetic, for nine choices of c, e^{beta/4} and L <= 9, it enumerates all pairs of a tick path and a sequence of held positions that the process of Lemma 5 can produce. For each pair it tracks the profit with both end costs and no switch after tick L, the likelihood ratio, the labels and the two end values of F, and it tests (4.1) as an equality; it also tests that every tick path has total probability exactly 2^{-L}. In floating point it tests: Lemma 3 and Claims 1 and 2 on a parameter grid; the uniformity of the ticks on paths of 11 ticks, up to 1e-9; the expectation of (4.1) and the bound of Lemma 4 for the explicit process at horizons 3000 and 6000, and the growth rate psi_c(beta) of beta E Pi - I between them; the bound of Lemma 4 against optimised random strategies, with positions in {-1,0,+1} for T <= 3 and in {-1,+1} for T = 3, 4; the breakpoints and (8.1); parts C1, C2, C4; part A, stock by stock and in total, on random two-stock markets with the best trader found by dynamic programming; and the growth rate in Lemma 8. In these floating-point tests W_c is computed by a search over 0.002 <= beta <= 80, which up to rounding gives a number not below the infimum; so the test of part A is slightly weaker than part A. Finally it tests by enumeration in integer arithmetic the exact fairness and the entropy of small coded markets of two blocks with unequal index lengths and a non-uniform family K.

## 12. The sample values

**Lemma 9.** The values W_c(R) satisfy

  0.77994 < W_0(1/2) < 0.77995, 0.61164 < W_{1/4}(1/2) < 0.61165,
  0.45794 < W_{1/2}(1/3) < 0.45795, 0.39316 < W_{3/4}(1/3) < 0.39317.

*Proof.* *Two slopes.* Let beta > 0 satisfy

  beta psi_c'(beta) <= R ln 2 + psi_c(beta).  (12.1)

Then psi_c'(beta) <= W_c(R) <= (R ln 2 + psi_c(beta))/beta. The upper bound is the definition of W_c. For the lower bound, psi_c is convex and differentiable by C1, so for every b > 0

  R ln 2 + psi_c(b) >= R ln 2 + psi_c(beta) + psi_c'(beta)(b - beta) >= b psi_c'(beta),

by (12.1). Divide by b and take the infimum over all b > 0.

*Closed forms.* Let M_c(beta) = m; since M_c(beta) >= m, this holds iff sinh(beta(m+1-2c)) > (m+1) sinh(beta). Then psi_c = S_{m+1}/m - S_m/(m+1) near beta, as the condition is open. Write q = e^beta and Q = e^{2 beta}, and use sinh(2v) = 2 sinh(v) cosh(v) and sinh(3v) = sinh(v)(4 cosh^2(v) - 1).

 - c = 0, m = 1: S_1 = 0, S_2 = ln cosh(beta). The condition is (Q+1)^2 > 4Q, and
   psi = ln(Q+1) - (1/2) ln Q - ln 2, psi' = (Q-1)/(Q+1).
 - c = 1/4, m = 1: S_1 = -ln(2C), S_2 = ln((4C^2-1)/(4C)) with C = cosh(beta/2). The condition is (q^2+q+1)^2 > 4q(q+1)^2, and
   psi = ln(q^2+q+1) - (1/2) ln(q+1) - (3/4) ln q - ln 2, psi' = (q^2-1)/(q^2+q+1) - (q-1)/(4(q+1)).
 - c = 1/2, m = 2: S_2 = -ln 2, S_3 = ln(2 cosh(beta)/3). The condition is (Q+1)^2 > 9Q, and
   psi = (1/2) ln(Q+1) - (1/4) ln Q - (1/2) ln 3 + (1/3) ln 2, psi' = (Q-1)/(2(Q+1)).
 - c = 3/4, m = 2: S_2 = -ln(4C), S_3 = ln((4C^2-1)/(6C)) with C = cosh(beta/2). The condition is (q^2+q+1)^2 > 9q(q+1)^2, and
   psi = (1/2) ln(q^2+q+1) - (1/6) ln(q+1) - (5/12) ln q - (1/2) ln 3 + (1/3) ln 2, psi' = (q^2-1)/(2(q^2+q+1)) - (q-1)/(12(q+1)).

Here 4C^2 - 1 = (q^2+q+1)/q and 2C = (q+1)/sqrt(q), and psi' is the derivative in beta, so that q and Q have derivatives q and 2Q.

*The four points.* Choose beta by Q = 914/113, q = 989/193, Q = 205/9 and q = 221/14 in this order. The four conditions hold: in the order of the cases, the two sides, rounded, are 82.6 > 32.4, 1049 > 769, 565 > 205 and 70742 > 40030. The slope psi' is a rational number at each point, and R ln 2 + psi and beta are rational combinations of logarithms of integers, because q^2+q+1 = 1206247/193^2 for q = 989/193 and = 52131/14^2 for q = 221/14. The logarithms needed are, cut off after ten decimals (so that each true value lies in [entry, entry + 10^{-10})):

  ln 2 = 0.6931471805..., ln 3 = 1.0986122886..., ln 14 = 2.6390573296...,
  ln 113 = 4.7273878187..., ln 193 = 5.2626901889..., ln 205 = 5.3230099791...,
  ln 214 = 5.3659760150..., ln 221 = 5.3981627015..., ln 235 = 5.4595855141...,
  ln 914 = 6.8178305714..., ln 989 = 6.8966943316..., ln 1027 = 6.9343972099...,
  ln 1182 = 7.0749631979..., ln 52131 = 10.8615150603..., ln 1206247 = 14.0030244445....

They follow from ln N = k ln 2 + ln x with N = 2^k x, 1 <= x < 2, and ln x = 2 sum_{j>=0} z^{2j+1}/(2j+1), z = (x-1)/(x+1) in [0,1/3), where the terms from j = J on add up to at most 2 z^{2J+1}/((2J+1)(1-z^2)); for ln 2 itself take z = 1/3. With these intervals one finds

  | c | R | psi_c'(beta) | R ln 2 + psi_c(beta) - beta psi_c'(beta) is at least | (R ln 2 + psi_c(beta))/beta is at most |
  |---|---|---|---|---|
  | 0 | 1/2 | 801/1027 = 0.779941577... | 0.000002815 | 0.779944272 |
  | 1/4 | 1/2 | 872067551/1425783954 = 0.611640738... | 0.000007363 | 0.611645246 |
  | 1/2 | 1/3 | 49/107 = 0.457943925... | 0.000004126 | 0.457946566 |
  | 3/4 | 1/3 | 6422037/16334380 = 0.393160744... | 0.000004985 | 0.393162552 |

(12.2)

The fourth column is positive, so (12.1) holds, and the third and fifth columns bound W_c(R) from below and above. QED

The hindsight levels are w_{1/4} = (2-1/2)/2 = 3/4 (m = 1), w_{1/2} = (4-1)/6 = 1/2 and w_{3/4} = (4-3/2)/6 = 5/12 (m = 2 in both).

**Three stocks.** Let n = 3, k = 2 and c = 3/4, so that 1 - k/n = 1/3. By part B, E Pi(h,X)/(3T) <= V_T(3,2,3/4)/(3T) <= W_{3/4}(1/3) < 0.39317 for every T >= 1, every law with all pairs fair and every trader h. Also by part B, V_T(3,2,3/4)/(3T) tends to W_{3/4}(1/3) >= 6422037/16334380 > 0.39316. So for every sufficiently large T one has V_T(3,2,3/4) > 0.39316 * 3T, and as V_T is a supremum, some law with all pairs fair and some trader have expected profit strictly above 0.39316 * 3T. By part D, E[max_g Pi(g,X)] is the same for all laws with all pairs fair and, divided by 3T, tends to w_{3/4} = 5/12; so this limit holds along every sequence of such laws. QED
