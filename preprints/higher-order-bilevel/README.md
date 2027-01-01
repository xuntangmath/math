# Higher-order smooth bilevel complexity

[Catalogue](../../CONTENTS.md#family-010) · [Proof guide](proof.md) · [Main theorem](../../lean/HigherOrderBilevel/Separation.lean#L67)

## Problem statement

> Is the Ω(κ^{13/6} ε^{-5/3}) lower bound for arbitrarily smooth (order p≥3) deterministic nonconvex-strongly-convex bilevel optimization nearly tight, achievable up to logarithmic factors by extending Carmon et al.'s higher-order methods?

## Where it comes from

[On the Condition Number Dependency in Bilevel Optimization](https://arxiv.org/abs/2511.22331) — Chen & Zhang, JMLR 2026

## Counterexample

Even with the exact lower minimizer at the start, a family of smooth nonlinear lower objectives forces a polynomial gap above $\kappa^{13/6}\varepsilon^{-5/3}$. For every fixed finite $p\ge3$, no fixed power of logarithms closes that gap in the deterministic oracle model.

The oracle supplies function values, gradients and two Hessian-vector products in a common direction. The construction leaves open the case of a quadratic lower objective with exact initialization. It does not address randomized algorithms or oracles that return full higher derivatives.

The [guide](proof.md) gives the precise quantifiers. The [construction](construction.md) derives the lower bound and checks the smoothness and initialization assumptions.

### Lean declarations

- [`HigherOrderBilevel.Initialized.no_polylog_upper_bound`](../../lean/HigherOrderBilevel/Separation.lean#L67)
- [`HigherOrderBilevel.Initialized.initialized_separation`](../../lean/HigherOrderBilevel/Separation.lean#L38)
- [`HigherOrderBilevel.no_uniform_budget`](../../lean/HigherOrderBilevel/LowerBound.lean#L74)
