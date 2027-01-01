# Counterexample catalogue

[Overview PDF](overview.pdf) · [Lean verification](lean/README.md) · [Home](README.md)

Each number identifies one question. The question page gives its original wording and sources. The guide explains which hypotheses the example satisfies and which conclusion fails.

| Family | Subject | Proof |
| --- | --- | --- |
| [001](#family-001) | [Static priority in multiway matching](preprints/multiway-matching/README.md) | [Guide](preprints/multiway-matching/proof.md) · [Lean](lean/Multiway.lean#L30) |
| [002](#family-002) | [Static prices in XOS auctions](preprints/xos-static/README.md) | [Guide](preprints/xos-static/proof.md) · [Lean](lean/XosStatic.lean#L86) |
| [003](#family-003) | [Sinkhorn updates for two Markov chains](preprints/sinkhorn-markov/README.md) | [Guide](preprints/sinkhorn-markov/proof.md) · [Lean](lean/SinkhornMarkov.lean#L88) |
| [004](#family-004) | [Expert coverage in offline reinforcement learning](preprints/expert-coverage/README.md) | [Guide](preprints/expert-coverage/proof.md) · [Lean](lean/ExpertCoverage/Separation.lean#L60) |
| [005](#family-005) | [Unknown distance in stochastic optimization](preprints/universal-sgd/README.md) | [Guide](preprints/universal-sgd/proof.md) · [Lean](lean/UniversalSGD/Statement.lean#L158) |
| [006](#family-006) | [Stability and averagedness](preprints/splitting-stability/README.md) | [Guide](preprints/splitting-stability/proof.md) · [Lean](lean/SplittingStability.lean#L66) |
| [007](#family-007) | [Rank-three sum-of-squares factorizations](preprints/low-rank-sos/README.md) | [Guide](preprints/low-rank-sos/proof.md) · [Lean](lean/LowRankSOS.lean#L29) |
| [008](#family-008) | [Spurious critical points in low-rank K-means](preprints/low-rank-kmeans/README.md) | [Guide](preprints/low-rank-kmeans/proof.md) · [Lean](lean/KMeans/Counterexample.lean#L61) |
| [009](#family-009) | [Large steps in deep logistic networks](preprints/deep-logistic/README.md) | [Guide](preprints/deep-logistic/proof.md) · [Lean](lean/DeepLogistic.lean#L14) |
| [010](#family-010) | [Higher-order methods for bilevel optimization](preprints/higher-order-bilevel/README.md) | [Guide](preprints/higher-order-bilevel/proof.md) · [Lean](lean/HigherOrderBilevel/Separation.lean#L67) |

## Matching and market design

<a id="family-001"></a>

### 001. [Bounded regret for priority policies in multiway matching](preprints/multiway-matching/README.md)

Five arrival types give a planning LP with a unique nondegenerate optimum and a tree as its support. Every static priority policy on the basic matches incurs expected regret of at least $t/80-4$ by time $t$.

[Question and sources](preprints/multiway-matching/README.md) · [Proof guide](preprints/multiway-matching/proof.md) · [`Multiway.counterexample`](lean/Multiway.lean#L30)

<a id="family-002"></a>

### 002. [Logarithmic competition complexity for XOS auctions with static prices](preprints/xos-static/README.md)

For each budget of $k$ buyer blocks, a two-buyer distribution leaves a welfare shortfall of at least $1/(4096k^4)$ relative to the one-block optimum. This rules out a logarithmic copy budget.

[Question and sources](preprints/xos-static/README.md) · [Proof guide](preprints/xos-static/proof.md) · [`XosStatic.not_logarithmic`](lean/XosStatic.lean#L86)

## Stochastic models and learning

<a id="family-003"></a>

### 003. [Inexact Sinkhorn iteration for Markov chain transport distances](preprints/sinkhorn-markov/README.md)

Two uniform two-state chains at discount $1/2$ leave an error of at least $1/(12(N+2))$ after $N$ policy updates. Extra evaluation sweeps leave the update unchanged, so polylogarithmically many rounds cannot suffice.

[Question and sources](preprints/sinkhorn-markov/README.md) · [Proof guide](preprints/sinkhorn-markov/proof.md) · [`SinkhornMarkov.no_polylog`](lean/SinkhornMarkov.lean#L88)

<a id="family-004"></a>

### 004. [Tight pessimistic offline RL near expert coverage](preprints/expert-coverage/README.md)

In a three-state model, an empirical Bernstein penalty makes the algorithm prefer a suboptimal action with probability tending to one. The expected gap scales as $N^{-1/2}$ while the proposed bound scales as $N^{-5/8}$ before logarithms.

[Question and sources](preprints/expert-coverage/README.md) · [Proof guide](preprints/expert-coverage/proof.md) · [`ExpertCoverage.no_polylog_bound`](lean/ExpertCoverage/Separation.lean#L60)

<a id="family-005"></a>

### 005. [Universal stochastic gradient method without bounded-domain regularization](preprints/universal-sgd/README.md)

Two one-dimensional quadratics have minimizers at $1$ and $k$. Their gradient observations can agree for all $k$ calls with probability at least $1/2$. No randomized method can attain the proposed uniform expected gap up to fixed logarithmic powers.

[Question and sources](preprints/universal-sgd/README.md) · [Proof guide](preprints/universal-sgd/proof.md) · [`UniversalSGD.no_universal_stochastic_gradient_method`](lean/UniversalSGD/Statement.lean#L158)

## Optimization methods

<a id="family-006"></a>

### 006. [Unconditional stability implies averagedness in splittings](preprints/splitting-stability/README.md)

A frugal splitting with three maximal monotone operators is unconditionally stable. On a solvable scalar instance, two pairs of inputs force contradictory strict norm inequalities in any Hilbert metric.

[Question and sources](preprints/splitting-stability/README.md) · [Proof guide](preprints/splitting-stability/proof.md) · [`SplittingStability.counterexample`](lean/SplittingStability.lean#L66)

## Nonconvex landscapes

<a id="family-007"></a>

### 007. [Low-rank sum of squares spurious minima, ternary quartics](preprints/low-rank-sos/README.md)

A ternary quartic has a second-order saddle of loss one. A matrix polynomial has a nonglobal local minimum. Both targets admit a zero-loss factorization at the same width.

[Question and sources](preprints/low-rank-sos/README.md) · [Proof guide](preprints/low-rank-sos/proof.md) · [`LowRankSOS.Ternary.refutation`](lean/LowRankSOS.lean#L29)

<a id="family-008"></a>

### 008. [Critical points of low-rank K-means lie near the planted clustering](preprints/low-rank-kmeans/README.md)

A partition with $K-1$ singleton clusters gives an exact second-order KKT point far from the planted clustering. The point persists even on Gaussian samples for which the semidefinite program uniquely recovers the planting.

[Question and sources](preprints/low-rank-kmeans/README.md) · [Proof guide](preprints/low-rank-kmeans/proof.md) · [`KMeans.counterexample`](lean/KMeans/Counterexample.lean#L61)

<a id="family-009"></a>

### 009. [Large-stepsize gradient descent for near-homogeneous deep networks](preprints/deep-logistic/README.md)

With one training example and depth at least two, the product network has $tL_t\to 0$ for every fixed positive stepsize. That refutes the two-sided $\Theta(1/t)$ claim. A separate cubic example defeats every uniform risk-only descent threshold.

[Question and sources](preprints/deep-logistic/README.md) · [Proof guide](preprints/deep-logistic/proof.md) · [`DeepLogistic.no_rate_threshold`](lean/DeepLogistic.lean#L14)

## Bilevel optimization

<a id="family-010"></a>

### 010. [Higher-order smooth bilevel complexity](preprints/higher-order-bilevel/README.md)

Even with the exact lower minimizer at the start, a family of smooth nonlinear lower objectives forces a polynomial gap above $\kappa^{13/6}\varepsilon^{-5/3}$. For every fixed finite $p\ge3$, no fixed power of logarithms closes that gap in the deterministic oracle model.

[Question and sources](preprints/higher-order-bilevel/README.md) · [Proof guide](preprints/higher-order-bilevel/proof.md) · [`HigherOrderBilevel.Initialized.no_polylog_upper_bound`](lean/HigherOrderBilevel/Separation.lean#L67)
