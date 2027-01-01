# Counterexamples for low-rank K-means

[Question 008](README.md) · [Lean library](../../lean/KMeans.lean) · [Catalogue](../../CONTENTS.md)

The proposed proximity statement fails for the hard nonnegative factorization. It also fails for a positive log barrier if the separation assumption is the only restriction on the signal and barrier scales.

## Main results

Write $A=XX^\top$ and let $P$ be the normalized planted matrix, with entries $1/m$ inside each of $K$ equal classes of size $m$ and zero elsewhere. The distance below is the **squared Frobenius distance between partition matrices**. The rank parameter $r$ denotes the number of factor columns.

**Hard nonnegativity.** For every $K\ge 2$, every $r\ge K$ and every data matrix, an exact second-order KKT point $U$ satisfies

$$
\|UU^\top-P\|_F^2 \ge 2(K-1)(1-1/m).
$$

The same $U$ works for all samples and has no unused columns. Every approximation criterion admitting these exact points inherits the lower bound. See [counterexample and no_uniform_neighborhood](../../lean/KMeans/Counterexample.lean). The example has matrix rank $K$, including when $r>K$. It has full column rank at $r=K$.

**Gaussian data.** Fix $K=2$, $d=1$, $n=10j$ with any positive integer $j$. There are $5j$ observations per class, with fixed labels and independent observations $X_i=\pm a+\sigma z_i$, $z_i\sim N(0,1)$. For any $a>0$, confidence $0\le q<1$, slack $\alpha>0$ and width $r\ge 2$, there is $\sigma_0>0$ so that throughout $0<\sigma\le\sigma_0$,

$$
2a>(1+\alpha)\sigma
\sqrt{4\left(1+\sqrt{1+2/(n\log n)}\right)\log n}.
$$

On one event of probability greater than $q$, the Peng–Wei SDP has unique optimizer $P$, and a hard-constrained exact second-order point has strictly worse objective and squared error at least $8/5$. The proof uses Mathlib's product of standard Gaussian measures. [gaussian_hard](../../lean/KMeans/Gaussian.lean) proves recovery directly. No external recovery theorem is assumed. The threshold is the specialization of [Xu et al., equation (6)](https://arxiv.org/pdf/2509.21675v2#page=4).

**Positive log barrier.** For the same model, choose $\mu\ge 200a^2$ and any absolute stationarity tolerance $\varepsilon>0$. With $\sigma_0$ now also depending on the tolerance, [gaussian_counterexample](../../lean/KMeans/Gaussian.lean) gives all the preceding recovery and distance conclusions together with a strictly positive width-five factor $V$. Its stationarity residual has Frobenius norm at most $\varepsilon$, and the minimization Lagrangian Hessian on the equality tangent space is bounded below by $(\mu n/50)I$. Moreover

$$
\|VV^\top-P\|_F^2\ge 3/4,
\qquad
\|VV^\top-WW^\top\|_F^2>10^{-4}
$$

for every global maximizer $W$ of the same width-five log-barrier problem. [noiseless_spurious](../../lean/KMeans/Exchange.lean) proves zero residual and failure of global optimality at $\sigma=0$.

The tolerance is chosen before the noise level. For the positive-noise result, the proof does not send $\varepsilon$ to zero on one fixed sample. For a curvature test requiring the positive lower bound $\sqrt\varepsilon$, take $\varepsilon\le(\mu n/50)^2$. The example permits arbitrarily small absolute $\mu$ if the signal is scaled too. It leaves open the regime $\mu/a^2\to0$ with the signal fixed, including the paper's recommended small-barrier strategy. It makes no prediction about the chance that a particular initialization reaches either example.

## Proof guide

### Why exact SDP recovery does not control hard-constrained critical points

The hard problem minimizes $-\langle A,UU^\top\rangle/2$ subject to $U\ge 0$, $UU^\top\mathbf1=\mathbf1$, and $\operatorname{tr}(UU^\top)=K$. The factor $1/2$ simplifies derivatives. [Model.lean](../../lean/KMeans/Model.lean) writes the KKT equations and the Hessian in coordinates for symmetric $A$. With row multipliers $y$, trace multiplier $t/2$, and inequality multipliers $M$, write

$$
S=y\mathbf1^\top+\mathbf1y^\top+tI-A,\qquad M=SU.
$$

The critical cone includes every $H$ satisfying the linearized equalities, $H_{ia}\ge0$ at every zero of $U$, and $\langle AU,H\rangle\ge0$. The second-order test is $\langle SH,H\rangle\ge0$ on this entire cone.

1. Form a wrong partition with $K-1$ singletons and one remaining block. Assign a column to each block. Assign every extra column to the first singleton. A block of $s$ rows and $c$ columns has entries $1/\sqrt{sc}$ on the block and zero elsewhere. [Partition.lean](../../lean/KMeans/Partition.lean) verifies feasibility and computes its Gram matrix.
2. In a block $B$, let $d_i$ denote the average of $A_{ij}$ over $j\in B$, and $\bar d_B$ its block average. Choose $t=-2u$ and $y_i=d_i-\bar d_B/2+u/|B|$. Within each block the row sums of $S$ vanish. Every cross-block entry becomes strictly positive for sufficiently large $u$. Thus $M$ vanishes on the support of $U$ and is strictly positive elsewhere. [Multipliers.lean](../../lean/KMeans/Multipliers.lean) constructs these multipliers.
3. Criticality implies $\langle M,H\rangle=0$. The sign conditions force $H$ to vanish off the support of $U$. Every column of $H$ is constant on its block. This is immediate on a singleton, and follows from subtracting two linearized row equations on a block with a single column. Consequently $\langle SH,H\rangle=0$. [Curvature.lean](../../lean/KMeans/Curvature.lean) checks this for every block having either one column or one row.
4. Each singleton contributes $1/m$ to the overlap with $P$, and the remaining block contributes at most one. Both partition matrices have squared norm $K$. [Distance.lean](../../lean/KMeans/Distance.lean) gives the claimed lower bound.

### Why the SDP succeeds on the same samples

Let $C$ be the total mass that a feasible SDP matrix $Z$ sends between the two planted classes. Testing positive semidefiniteness on $e_i-P_{i,:}^\top$ and $e_i-e_j$ gives

$$
Z_{ii}\ge 1/m-2C_i/m,\qquad 2 Z_{ij}\le Z_{ii}+Z_{jj},
$$

where $C_i$ is the mass leaving the planted class in row $i$. The trace and row equalities then give $\sum_{ij}|Z_{ij}-P_{ij}|\le10C$. The ideal Gram matrix $A_0$ has entries $a^2$ within classes and $-a^2$ across them. Its score advantage for $P$ over $Z$ is $2a^2 C$. Entrywise perturbations of size at most $a^2/10$ leave an advantage of at least $a^2 C$, strictly positive for $Z\ne P$. See [SDP.lean](../../lean/KMeans/SDP.lean) and [Recovery.lean](../../lean/KMeans/Recovery.lean).

### Why a strictly positive example needs a separate argument

[Xu et al., equation (3) and Assumption 1](https://arxiv.org/pdf/2509.21675v2#page=2) maximize $\langle A,VV^\top\rangle+\mu\sum_{ik}\log V_{ik}$ over positive factors with the row and trace equalities. Their [Lemma 5](https://arxiv.org/pdf/2509.21675v2#page=26) describes isolation at $r=K$ under hard nonnegativity. The zero entries in the hard construction exclude it from the log domain.

Set $b^2=n/5$. Divide the observations into five equal groups, half of each planted label per group. Row $i$ in group $g(i)$ has entry $6/(10b)$ in column $g(i)$ and $1/(10b)$ in every other column. [Interior.lean](../../lean/KMeans/Interior.lean) proves feasibility and the distance estimate. The clean matrix satisfies $A_0V=0$ by cancellation of the two labels.

[Barrier.lean](../../lean/KMeans/Barrier.lean) uses the negative objective for minimization and constant row multipliers $c/2$ with $c=35\mu/3$, together with trace multiplier $t/2$ where $t=-50\mu b^2/3$. If $C_k(H)=\sum_i H_{ik}$, the stationarity residual and Hessian form are

$$
R_{ik}=-2(AV)_{ik}-\mu/V_{ik}+cC_k(V)+tV_{ik},
$$

$$
Q(H)=-2\langle AH,H\rangle+c\sum_k C_k(H)^2+
\sum_{ik}(\mu/V_{ik}^2+t)H_{ik}^2.
$$

The last three terms of $R$ cancel. For tangent $H$ the row constraints give $C_{g(i)}(H)=-2b^2\sum_k H_{ik}$. A rowwise sum-of-squares estimate in [Tangent.lean](../../lean/KMeans/Tangent.lean) bounds the last two terms of $Q$ below by $\mu b^2\|H\|_F^2/5$. If $\max_{ij}|A_{ij}|\le\mu/100$, the data term costs at most $\mu b^2\|H\|_F^2/10$.

The formal stationarity tests use these explicit derivative formulas. They do not invoke an automatic differentiation package or assume convergence of an optimization algorithm.

[Exchange.lean](../../lean/KMeans/Exchange.lean) exchanges two sets of rows so that the first column has all its large entries on positive observations. This keeps the log penalty unchanged and gains at least $na^2/20$ in the clean data term. [Comparison.lean](../../lean/KMeans/Comparison.lean) proves that the gain persists for any factor with a sufficiently close Gram matrix and for perturbed data. This gives the distance bound from every global barrier optimizer.

Finally, [HighSignal.lean](../../lean/KMeans/HighSignal.lean) bounds all the standardized noise coordinates on a measurable event of probability greater than $q$. It chooses a deterministic upper limit on $\sigma$ to achieve the required separation and

$$
\max_{ij}|A_{ij}-(A_0)_{ij}|\le\min\{a^2/100,\varepsilon/(2n)\}.
$$

[Gaussian.lean](../../lean/KMeans/Gaussian.lean) specializes the event to independent standard Gaussian coordinates. It works for every positive integer $j$ and every $q<1$, including confidence tending to one as $j$ increases.

### Relation to the LoRA argument

[Jang, Lee and Ryu, Theorem 4.1 and Lemma 4.3](https://arxiv.org/pdf/2402.11867v3#page=5) study an unconstrained factorization and a generic perturbation. In the hard problem here, the entrywise inequalities restrict the critical cone. A null vector of the factor alone does not supply arbitrary admissible directions for testing the slack matrix. The explicit cone calculation above covers every width, including widths where the example has dependent columns.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh KMeans
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/KMeans/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
