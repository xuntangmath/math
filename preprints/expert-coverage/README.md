# Tight pessimistic offline RL near expert coverage

[Catalogue](../../CONTENTS.md#family-004) · [Proof guide](proof.md) · [Main theorem](../../lean/ExpertCoverage/Separation.lean#L60)

## Problem statement

> In discounted tabular offline RL with expert concentrability C\* between 1+1/N and 2, Bernstein-type VI-LCB attains suboptimality of order S/N + sqrt(S(C\*-1)/N), up to horizon and log factors.

## Where it comes from

**September 2020**

[Toward the Fundamental Limits of Imitation Learning](https://arxiv.org/abs/2009.05990) — Rajaraman et al., NeurIPS 2020

Coupling the expert and learner gives zero suboptimality when the dataset contains every visited state. A bound on the chance of missing a state controls the remaining error.

**March 2021**

[Bridging offline reinforcement learning and imitation learning: A tale of pessimism](https://arxiv.org/abs/2103.12021) — Rashidinejad et al., NeurIPS 2021

In offline tabular MDPs with N samples, S states and expert concentrability C\* in [1+1/N, 1+O(1)], does VI-LCB achieve the lower bound S/N + sqrt(S(C\*-1)/N) instead of the proven sqrt(SC\*/N) upper bound?

> We conjecture that VI-LCB is optimal even this regime and the current gap is an artifact of our analysis.

**April 2022**

[Settling the sample complexity of model-based offline reinforcement learning](https://arxiv.org/abs/2204.05275)

The abstract gives minimax rates of order $\sqrt{SC^\star/N}$ for model-based offline RL. It leaves the refined VI-LCB rate of $S/N+\sqrt{S(C^\star-1)/N}$ unsettled.

**Proposed extension**

Prove that Bernstein-type VI-LCB attains S/N + sqrt(S(C\*-1)/N) suboptimality, up to horizon and log factors, for C\* between 1+1/N and 2.

## Counterexample

In a three-state model, an empirical Bernstein penalty makes the algorithm prefer a suboptimal action with probability tending to one. The expected gap scales as $N^{-1/2}$ while the proposed bound scales as $N^{-5/8}$ before logarithms.

The counterexample applies to the specified Bernstein versions of VI-LCB. It leaves the original Hoeffding version open.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`ExpertCoverage.no_polylog_bound`](../../lean/ExpertCoverage/Separation.lean#L60)
- [`ExpertCoverage.published_failure`](../../lean/ExpertCoverage/Limit.lean#L55)
