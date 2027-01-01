# Inexact Sinkhorn iteration for Markov chain transport distances

[Catalogue](../../CONTENTS.md#family-003) · [Proof guide](proof.md) · [Main theorem](../../lean/SinkhornMarkov.lean#L88)

## Problem statement

> For Sinkhorn value iteration computing optimal transport distances between Markov chains, with m inexact evaluation steps per round, the distance error is within epsilon after a number of rounds polynomial in 1/(1-gamma) and log(1/epsilon).

## Where it comes from

**June 2020**

[Optimal Transport for Stationary Markov Chains via Policy Iteration](https://arxiv.org/abs/2006.07998) — O'Connor, McGoff & Nobel, JMLR 2022

The abstract describes stability for policy iteration in Markov chain transport. It gives no rate in the effective horizon for Sinkhorn value iteration with a finite number of evaluation steps.

**June 2024**

[Bisimulation Metrics are Optimal Transport Distances, and Can be Computed Efficiently](https://arxiv.org/abs/2406.04056) — Calo et al., NeurIPS 2024

Can the convergence guarantees for Sinkhorn-style value and policy iteration computing optimal transport distances between Markov chains (discounted occupancy couplings, bisimulation metrics) be extended to inexact projection and evaluation steps (finite m), possibly with worse dependence on 1/(1-γ)?

> We conjecture that this limitation can be addressed with a more careful analysis, and results similar to those of Theorems 2 and 6 can be shown, potentially at the price of a worse dependence on the effective horizon 1/(1 − γ) [Scherrer et al., 2012, 2015], by making use of the techniques of Geist et al. [2019] and Moulin and Neu [2023] for analyzing regularized dynamic-programming algorithms.

**April 2026**

[Value Mirror Descent for Reinforcement Learning](https://arxiv.org/abs/2604.06039) — Jia & Lan, arXiv 2026

Each iteration runs a Bregman prox-mapping step on the one-step Bellman operator to choose the next policy, then updates the value with that policy's operator, with no policy evaluation.

**Proposed extension**

Prove that Sinkhorn value iteration with m inexact evaluation steps per round reaches error ε in rounds polynomial in 1/(1−γ) and log(1/ε).

## Counterexample

Two uniform two-state chains at discount $1/2$ leave an error of at least $1/(12(N+2))$ after $N$ policy updates. Extra evaluation sweeps leave the update unchanged, so polylogarithmically many rounds cannot suffice.

The example covers positive learning rates, positive finite sweep counts, and both the averaged-occupancy and rounded last-policy outputs of the specified iteration.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`SinkhornMarkov.no_polylog`](../../lean/SinkhornMarkov.lean#L88)
- [`SinkhornMarkov.error_lower`](../../lean/SinkhornMarkov.lean#L34)
