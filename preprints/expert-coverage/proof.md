# Empirical Bernstein VI-LCB can reject a well-covered expert

[Question 004](README.md) · [Lean library](../../lean/ExpertCoverage.lean) · [Catalogue](../../CONTENTS.md)

The proposed uniform near-expert rate fails for the Bernstein VI-LCB rule in [Li et al., Algorithm 1 and Eq. (28)](https://arxiv.org/pdf/2204.05275v4#page=10). For every sufficiently large sample size $N$ there is a three-state, two-action instance with discount $1/2$ and deterministic rewards such that

$$
 C^\star=1+N^{-1/4},\qquad
 \Pr(\widehat\pi(s_0)\ne\pi^\star(s_0))\longrightarrow 1,\qquad
 \sqrt N\,\mathbb E[J(\pi^\star)-J(\widehat\pi)]\longrightarrow 1.
$$

Here the instance varies with $N$ as allowed in a uniform sample-complexity statement. Its proposed bound before log factors is

$$
 \frac{3}{N} + \sqrt{\frac{3(C^\star-1)}{N}}
 = \frac{3}{N}+\sqrt{3}\,N^{-5/8}.
$$

Multiplying by any fixed power of $\log N$ still gives $o(N^{-1/2})$. The discount and both cardinalities are fixed. No horizon factor can account for the difference.

## Lean statements

All names below are in the `ExpertCoverage` namespace. The root import is [ExpertCoverage.lean](../../lean/ExpertCoverage.lean).

| Theorem | What Lean checks |
|---|---|
| [published_failure](../../lean/ExpertCoverage/Limit.lean#L55) | Both limits above for the published penalty with $c_b=144$, $\delta=1/N$ and $\lceil 2\log(2N)\rceil+1$ iterations. |
| [separation](../../lean/ExpertCoverage/Separation.lean#L30) | For each $K\ge 0$, integer $d\ge 0$ and $\varepsilon>0$, the expected loss exceeds $K(\log N)^d$ times the proposed bound for all sufficiently large $N$. The realized loss exceeds the same threshold with probability at least $1-\varepsilon$. |
| [no_polylog_bound](../../lean/ExpertCoverage/Separation.lean#L60) | The explicit negation of the uniform expected-rate claim on this family, for every positive iteration schedule at $\delta=1/N$. |
| [finite_failure](../../lean/ExpertCoverage/LowerBound.lean) | A nonasymptotic probability and expectation lower bound under explicit scalar inequalities on $N$ and the log parameter. |
| [Split.separation](../../lean/ExpertCoverage/SplitRate.lean#L102) | The same expected-rate obstruction for a Bernstein variant with fresh batches, frequency initialization and strict policy retention. The benchmark uses the total sample count. |

The main separation covers any fixed $c_b>0$, any confidence level $N^{-b}\le\delta<1$ for fixed positive integer $b$, and every greedy policy from any positive iteration, even one chosen after seeing the data. The result concerns the standard single-policy ratio $d^\star(s,a)/\mu(s,a)$.

## Construction

The process starts at $s_0$. The other states $g$ and $z$ are absorbing. The name “safe” refers to a deterministic action, which has lower return. Set $\Delta=N^{-1/2}$.

| State | Action | Immediate reward | Successor |
|---|---|---:|---|
| $s_0$ | Expert | $0$ | $g$ or $z$, each with probability $1/2$ |
| $s_0$ | Safe | $1/2-\Delta$ | $z$ |
| $g$ | Either | $1$ | $g$ |
| $z$ | Either | $0$ | $z$ |

The returns at $g,z$ are $2,0$. The expert earns $1/2$ from $s_0$. The safe action loses exactly $\Delta$. Lean uses `false` for the expert and `true` for the safe action. [Model.lean](../../lean/ExpertCoverage/Model.lean) verifies the stochastic kernel, reward bounds, unique Bellman solutions, optimality and the unique normalized discounted occupancy satisfying the flow equations.

The expert's state occupancy is $(1/2,1/4,1/4)$. Let $q=(1+N^{1/4})^{-1}$. The logging distribution $\mu$ puts mass $1-q$ on the expert's normalized state-action occupancy and mass $q$ on the safe action at $s_0$. Thus the least valid coverage coefficient is $1/(1-q)=1+N^{-1/4}$, which lies in $[1+1/N,2]$. The setup uses independent offline transitions drawn from $\mu(s,a)P(s'|s,a)$, as in [Rashidinejad et al., Sections 2.2–2.3](https://arxiv.org/pdf/2103.12021v2#page=10).

[Data.lean](../../lean/ExpertCoverage/Data.lean) checks this joint law on all triples and uses a product of $N$ record probabilities. [Records.lean](../../lean/ExpertCoverage/Records.lean) proves that grouping records by their five possible types gives the raw empirical counts, rewards and transition averages.

## Why the lower confidence scores reverse

Write $n$ for the row count, $v$ for the empirical variance of the successor value, and $L=c_b\log(2N/\delta)$. With $\gamma=1/2$, the published penalty for observed rows is

$$
 b(n,v)=\min\big\{\max\{\sqrt{Lv/n},4L/n\},2\big\}+5/N .
$$

[Penalty.lean](../../lean/ExpertCoverage/Penalty.lean) also covers the additive radius $\sqrt{Lv/n}+4L/n$. More generally the proof uses nonnegative penalties, a penalty of at least $2$ at zero count, a lower bound $\min\{\sqrt{Lv/n},2\}$ on observed rows and an upper bound $4L/n+5/N$ when $v=0$. The two concrete instances prove these conditions directly.

The safe action receives about $N^{3/4}$ observations, always with the same successor. Its penalty is $O(\log N/N^{3/4})=o(\Delta)$. The expert receives order $N$ observations. If the winning state's estimated value is large, the expert's empirical variance stays bounded away from zero and its penalty is at least order $\sqrt{\log N/N}$. If that value is small, the expert already has a low empirical mean.

More precisely, set $x=N^{1/8}$ and fix $w\ge 1$. On the event that each record count is within $w\sqrt N$ of its expectation, [Counts.lean](../../lean/ExpertCoverage/Counts.lean) gives at least $x^6/4$ safe observations and bounds the empirical expert success fraction by $1/2+8w\Delta$. [Algorithm.lean](../../lean/ExpertCoverage/Algorithm.lean) proves that the losing state always has estimate zero and all estimates lie in $[0,2]$. [Comparison.lean](../../lean/ExpertCoverage/Comparison.lean) then proves, for every positive iteration on this same event,

$$
 \widehat Q(s_0,\mathrm{expert})\le 1/2-2\Delta
 <\widehat Q(s_0,\mathrm{safe}).
$$

[Sampling.lean](../../lean/ExpertCoverage/Sampling.lean) bounds the event probability below by $1-1/w^2$ using exact count moments. [Rate.lean](../../lean/ExpertCoverage/Rate.lean) shows that every fixed $w$ works eventually. This explains the failure of a missing-mass argument here. The expert is observed frequently, yet its variance penalty changes the greedy action.

## Sample splitting and scope

[Split.lean](../../lean/ExpertCoverage/Split.lean) uses $T+1$ independent blocks of $m$ observations each, total $N=(T+1)m$. The first block initializes the most frequent action and subsequent blocks update only on strict improvement. [Clipping.lean](../../lean/ExpertCoverage/Clipping.lean) proves equivalence of the clipped and raw empirical improvement tests. The penalty uses row counts and the offset at block size $m$, with $L=c_b\log(2N^2)$. This corresponds to confidence $1/N$ divided across blocks.

For any fixed $\beta>0$ and $1\le T$ with $T+1\le\beta\log m$, the split construction takes $x=m^{1/8}$, so $C^\star=1+m^{-1/4}$. [FourthMoment.lean](../../lean/ExpertCoverage/FourthMoment.lean) and [Blocks.lean](../../lean/ExpertCoverage/Blocks.lean) control the joint event across blocks. For large enough $m$, the expected loss is at least $1/(2\sqrt m)$ and exceeds any fixed polylogarithmic multiple of the benchmark at total budget $N$.

[The original 2021 VI-LCB, Eq. (19)](https://arxiv.org/pdf/2103.12021v2#page=19) uses a Hoeffding penalty. The zero-variance upper bound above does not apply to it. The proof leaves that algorithm and other modified penalties outside the stated class open. The example is consistent with the usual $C^\star$-dependent upper bound. [Rajaraman et al.](https://arxiv.org/abs/2009.05990v1) study imitation from expert trajectories, a different observation model.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh ExpertCoverage
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/ExpertCoverage/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
