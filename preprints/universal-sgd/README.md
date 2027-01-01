# Universal stochastic gradient method without bounded-domain regularization

[Catalogue](../../CONTENTS.md#family-005) · [Proof guide](proof.md) · [Main theorem](../../lean/UniversalSGD/Statement.lean#L158)

## Problem statement

> For stochastic convex minimization over an unbounded domain with Hölder-smooth objective and variance σ², give a universal distance-adaptive method whose expected gap is O(inf_ν L_ν D^{1+ν}/k^{(1+ν)/2} + σD/√k) up to log factors, where D is the unknown initial distance.

## Where it comes from

**May 2023**

[DoWG Unleashed: An Efficient Universal Parameter-Free Gradient Descent Method](https://arxiv.org/abs/2305.16284) — Khaled, Mishchenko & Jin, NeurIPS 2023

Normalize each gradient step by a sum of squared gradient norms weighted by squared running distances, $v_t=\sum_k \bar r_k^2\|\nabla f(x_k)\|^2$, where $\bar r_k$ is the largest distance from $x_0$ so far, and use stepsize $\bar r_t^2/\sqrt{v_t}$.

**February 2024**

[Universal gradient methods for stochastic convex optimization](https://arxiv.org/abs/2402.03210) — Rodomanov et al., ICML 2024

Can universal adaptive methods for stochastic convex optimization achieve the same guarantees without replacing the original problem by a modified problem with bounded-domain regularization?

> Nonetheless, it is still an interesting open question whether the same type of results can be obtained without this (somewhat artificial) replacement of the original problem.

**April 2024**

[Accelerated Parameter-Free Stochastic Optimization](https://arxiv.org/abs/2404.00666)

The U-DoG method is near-optimal for smooth and nonsmooth stochastic problems given loose bounds on distance and noise.

**October 2025**

[Accelerated Distance-adaptive Methods for Hölder Smooth and Convex Optimization](https://arxiv.org/abs/2510.22135) — Ren, Xu & Deng, NeurIPS 2025

Theorem 3 of the full paper gives a distance-adaptive stochastic rate with a $\sigma D/\sqrt K$ term under a bounded-domain assumption.

**Proposed extension**

Find a universal distance-adaptive method with the same expected gap up to log factors on the original unbounded problem, with unknown initial distance.

## Counterexample

Two one-dimensional quadratics have minimizers at $1$ and $k$. Their gradient observations can agree for all $k$ calls with probability at least $1/2$. No randomized method can attain the proposed uniform expected gap up to fixed logarithmic powers.

The method receives stochastic gradients on an unbounded domain. A separate construction fixes the noise scale and permits arbitrarily small positive initial distances.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`UniversalSGD.no_universal_stochastic_gradient_method`](../../lean/UniversalSGD/Statement.lean#L158)
- [`UniversalSGD.universal_rate_fails_unit_noise`](../../lean/UniversalSGD/Statement.lean#L145)
