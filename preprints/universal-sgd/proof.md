# Why the proposed universal stochastic gradient bound fails

[Question 005](README.md) · [Lean library](../../lean/UniversalSGD.lean) · [Catalogue](../../CONTENTS.md)

The proposed **uniform expected-gap guarantee is false** in the stochastic gradient oracle model. Lean proves its negation in [`no_universal_stochastic_gradient_method`](../../lean/UniversalSGD/Statement.lean). The counterexamples are convex quadratics on the full real line, with independent samples, exact finite variance, and strictly positive initial distance.

## What Lean proves

Start at $x_0=0$. Let $D=|x^\star|$ and let $\sigma$ be the standard deviation of the gradient noise. For any fixed $C\ge 0$ and integer $a\ge0$, every sufficiently large budget $k$ and every randomized method admit a problem on which the expected gap exceeds

$$
C\left(1+|\log k|+|\log D|+|\log\sigma|\right)^a
\left(8\inf_{(\nu,L)}\frac{L D^{1+\nu}}{k^{(1+\nu)/2}}
       +\frac{4\sigma D}{\sqrt{k}}\right).
$$

The infimum runs over $0\le\nu\le1$ and $L\ge0$ satisfying the global Hölder inequality for the derivative. The pair $(1,1)$ is valid for every counterexample. The formalization establishes that the candidate set is nonempty and bounded below. It uses the smooth endpoint to upper-bound the infimum.

The statement is uniform over instances. The budget threshold and constants must be independent of the problem. The method may depend on the budget. The proof allows it to see all $k$ sampled gradient functions and return any probability distribution given those samples. This includes adaptive queries, early stopping within budget, and randomized output selection. The method receives no exact population objective or minimizer. The sample distributions have finite support, so the outer expectation is a finite weighted sum. The inner expectation is a nonnegative integral that also handles infinite risk.

## Two indistinguishable experiments

For $d>0$, use $f_d(x)=x^2/2-dx$. Its unique minimizer is $d$, its gradient is 1-Lipschitz, and the gap is $(x-d)^2/2$. The sample gradient is $x-Z$ with $\mathbb E Z=d$. Every query reveals $Z$ exactly. A fresh independent sign $\epsilon$ takes values $-1,1$ with equal probabilities.

For each $k\ge2$, consider two instances.

| Instance | $D$ | Sample $Z$ | Exact $\sigma^2$ |
| --- | --- | --- | --- |
| Far | $k$ | $k+\epsilon$ | $1$ |
| Near | $1$ | $k+\epsilon$ with probability $1-1/(2k)$, otherwise $k+2k(1-k)+\epsilon$ | $1+(2k-1)(k-1)^2$ |

The near oracle uses the far law on all $k$ calls with probability $q=(1-1/(2k))^k\ge1/2$. Conditional on this event, the full sample list has the far distribution, including for a method that adapts its query points. A common output $y$ then satisfies

$$
\frac{(y-1)^2}{2}+\frac{(y-k)^2}{2}
=\left(y-\frac{k+1}{2}\right)^2+\frac{(k-1)^2}{4}.
$$

Writing $R_1,R_k$ for the two expected gaps gives
$R_1+q R_k\ge q(k-1)^2/4$. Thus one risk exceeds $(k-1)^2/16$. On both problems the smooth benchmark $B=D^2/k+\sigma D/\sqrt{k}$ is at most $3k$. Since $k-1\ge k/2$, the hard instance satisfies

$$
\boxed{\mathbb E[f(\hat x)-f^\star]>\frac{k}{192}B.}
$$

Both $D$ and $\sigma$ lie in polynomial ranges, $1\le D\le k$ and $1\le\sigma\le k^2$. Every fixed power of the logarithmic factor above grows more slowly than $k$. The factor $k/192$ is relative to $B$ with coefficients one. Lean separately includes the constants 8 and 4 in the asymptotic impossibility theorem.

## What this implies for distance control

[`forced_excursion`](../../lean/UniversalSGD/Excursion.lean) shows that if the far risk is below $(k-1)^2/16$, the near output satisfies $\Pr(\hat x\ge(k+1)/2)\ge1/4$ even though $D=1$. Accuracy on the far problem therefore forces a large displacement with constant probability on the near problem. If the output is a convex combination of iterates, at least one iterate must reach that threshold on the same event. The Lean theorem concerns the output directly.

## When the exact noise scale is known

[`universal_rate_fails_unit_noise`](../../lean/UniversalSGD/Statement.lean) fixes $\sigma=1$ on both instances and allows arbitrarily small positive $D$. Take $r=1/2$ and $0<d\le1/4$. The far sample is $r+\epsilon$. The near oracle uses that law half the time and otherwise returns
$2d-r+\epsilon\sqrt{1-2(r-d)^2}$. Both variances equal one. The probability of using the shared law throughout is $2^{-k}$.

At each fixed budget, the near target tends to zero as $d$ decreases, even with the logarithmic factor. The far target tends to zero as $k$ increases. The two-point inequality rules out both targets uniformly. This second argument can require extremely small $d$. It leaves open guarantees with a supplied positive distance floor and known noise, additive error terms, or an instance-dependent onset of convergence.

## Reading and checking the proof

| File | Main content |
| --- | --- |
| [Statement.lean](../../lean/UniversalSGD/Statement.lean) | General oracle problem, the Hölder infimum, and the final negation |
| [Experiment.lean](../../lean/UniversalSGD/Experiment.lean) | Independent finite draws and the common part of their joint law |
| [Quadratic.lean](../../lean/UniversalSGD/Quadratic.lean) | Convexity, derivative, gap, adaptive simulation, and `risk_pair` |
| [Oracles.lean](../../lean/UniversalSGD/Oracles.lean) | Unbiasedness and exact variance of both constructions |
| [LowerBound.lean](../../lean/UniversalSGD/LowerBound.lean) | `hard_pair` and `finite_lower_bound` for every $k\ge2$ |
| [Polylog.lean](../../lean/UniversalSGD/Polylog.lean) | Explicit control of logarithms and the uniform limit |
| [KnownNoise.lean](../../lean/UniversalSGD/KnownNoise.lean) | Impossibility with known unit noise and no distance floor |
| [Excursion.lean](../../lean/UniversalSGD/Excursion.lean) | Probability of a large displacement |

## Relation to the cited results

[Rodomanov et al., arXiv:2402.03210v2](https://arxiv.org/pdf/2402.03210v2), Assumption 2.1 and Theorem 4.2, use a known upper bound on the diameter of the feasible domain. Here $D$ measures distance to the optimum from one starting point. [Khaled, Mishchenko and Jin, arXiv:2305.16284v4](https://arxiv.org/pdf/2305.16284v4), Section 7 and Lemma 4, analyze the unconstrained DoWG extension with exact gradients and an initial radius no larger than the initial distance. The lower bound here concerns stochastic observations. For related impossibility results in stochastic convex optimization, see [Attia and Koren, ICML 2024](https://proceedings.mlr.press/v235/attia24a.html) and [Carmon and Hinder, COLT 2024](https://proceedings.mlr.press/v247/carmon24a.html).

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh UniversalSGD
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/UniversalSGD/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
