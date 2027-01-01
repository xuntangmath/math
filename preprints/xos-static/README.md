# Logarithmic competition complexity for XOS auctions with static prices

[Catalogue](../../CONTENTS.md#family-002) · [Proof guide](proof.md) · [Main theorem](../../lean/XosStatic.lean#L86)

## Problem statement

> For XOS combinatorial auctions with product distributions on k copies, show that static item prices reach a 1-eps fraction of optimal welfare with k = O(log(1/eps)) copies.

## Where it comes from

**August 2021**

[Tight Guarantees for Static Threshold Policies in the Prophet Secretary Problem](https://arxiv.org/abs/2108.12893) — Arnosti & Ma, OR 2022

The threshold bound takes the smaller of expected utilization $\mathsf{UT}_k$ and an acceptance-rate term $\mathsf{AR}_k(d)=\min(1,k/(d+1))$.

**February 2024**

[The Competition Complexity of Prophet Inequalities](https://arxiv.org/abs/2402.11084) — Brustle et al., MOR 2025

In the single-choice prophet inequality with k copies of the instance, can static prices achieve a (1-ε)-competition complexity that is logarithmic in 1/ε for submodular and XOS combinatorial auctions, and can dynamic prices achieve doubly-exponential convergence?

> Whether this can also be achieved with static prices remains open, just as the question of whether a double-exponentially fast approach is possible with dynamic prices.

**November 2026**

[How Many Prices Suffice? Pricing in Multi-Unit Combinatorial Prophet Inequalities](https://arxiv.org/abs/2611.35365)

The abstract concerns static pricing with $k$ copies for XOS valuations. In that setting the ratio stays at $1/2$, below the proposed $1-\varepsilon$ target for small $\varepsilon$.

**Proposed extension**

Prove that static item prices reach a 1-eps fraction of optimal welfare with only order log(1/eps) copies for XOS auctions.

## Counterexample

For each budget of $k$ buyer blocks, a two-buyer distribution leaves a welfare shortfall of at least $1/(4096k^4)$ relative to the one-block optimum. This rules out a logarithmic copy budget.

The buyers arrive in a fixed order within each independent block. They share one inventory across blocks, and the bound allows favorable online tie-breaking.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`XosStatic.not_logarithmic`](../../lean/XosStatic.lean#L86)
- [`XosStatic.counterexample`](../../lean/XosStatic/Family.lean#L122)
