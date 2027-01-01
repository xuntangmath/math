# Large-stepsize gradient descent for near-homogeneous deep networks

[Catalogue](../../CONTENTS.md#family-009) · [Proof guide](proof.md) · [Main theorem](../../lean/DeepLogistic.lean#L14)

## Problem statement

> Arbitrarily large-stepsize gradient descent on logistic loss for near-M-homogeneous deep networks: once the risk falls below a threshold, the risk decreases monotonically at rate Θ(1/t) and a modified normalized margin increases.

## Where it comes from

**August 2022**

[Feature selection with gradient descent on two-layer networks in low-rotation regimes](https://arxiv.org/abs/2208.02789) — Telgarsky, ICLR 2023

For gradient descent or flow on homogeneous networks with logistic loss, does the dual variable (normalized loss weights q(t)) converge, even for linear predictors in general settings?

**June 2024**

[Large Stepsize Gradient Descent for Non-Homogeneous Two-Layer Networks: Margin Improvement and Fast…](https://arxiv.org/abs/2406.08654) — Cai et al., NeurIPS 2024

For large-stepsize gradient descent on logistic loss with near-homogeneous two-layer networks, does the iterate converge in direction, and do margin improvement results extend from near 1-homogeneity to near L-homogeneous predictors?

> It remains open to show directional convergence and to extend our near 1-homogenity condition to a “near L-homogeneity” condition.

**February 2025**

[Implicit Bias of Gradient Descent for Non-Homogeneous Deep Networks](https://arxiv.org/abs/2502.16075) — Cai et al., ICML 2025

The authors extend margin improvement and directional convergence to near-homogeneous deep networks for gradient flow and small-step gradient descent.

Replace the normalized margin by a modified margin $\gamma^{\mathsf{GF}}=(\phi(\mathcal{L})-\mathsf{p}_a(\|\theta\|))/\|\theta\|^M$, using a soft minimum $\phi$ and an offset polynomial $\mathsf{p}_a$ that absorbs the non-homogeneous error.

**Proposed extension**

Establish the same monotone risk, Θ(1/t) rate and growing modified margin for arbitrarily large stepsize on near-M-homogeneous deep networks.

## Counterexample

With one training example and depth at least two, the product network has $tL_t\to 0$ for every fixed positive stepsize. That refutes the two-sided $\Theta(1/t)$ claim. A separate cubic example defeats every uniform risk-only descent threshold.

The first trajectory rules out the claimed two-sided rate even after a restart. The one-step increase addresses a threshold independent of the starting weights.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`DeepLogistic.no_rate_threshold`](../../lean/DeepLogistic.lean#L14)
- [`DeepLogistic.no_descent_threshold`](../../lean/DeepLogistic.lean#L25)
