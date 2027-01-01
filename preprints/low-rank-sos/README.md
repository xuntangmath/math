# Low-rank sum of squares spurious minima, ternary quartics

[Catalogue](../../CONTENTS.md#family-007) · [Proof guide](proof.md) · [Main theorem](../../lean/LowRankSOS.lean#L29)

## Problem statement

> Does the objective ||sum_{i=1}^r u_i^2 - p||^2 for sum-of-squares decomposition have no spurious second-order critical points for low rank r in the cases where nonnegativity equals sum of squares, namely ternary quartics and matrix polynomials?

## Where it comes from

[Low-Rank Univariate Sum of Squares Has No Spurious Local Minima](https://arxiv.org/abs/2205.11466) — Legat, Yuan & Parrilo, SIOPT 2023

## Counterexample

A ternary quartic has a second-order saddle of loss one. A matrix polynomial has a nonglobal local minimum. Both targets admit a zero-loss factorization at the same width.

The two rank-three examples use coefficient norms. The family for arbitrary width varies the inner product with the width. The [guide](proof.md#scope-and-sources) credits earlier counterexamples.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`LowRankSOS.Ternary.refutation`](../../lean/LowRankSOS.lean#L29)
- [`LowRankSOS.MatPoly.refutation`](../../lean/LowRankSOS.lean#L44)
- [`LowRankSOS.Family.refutation`](../../lean/LowRankSOS.lean#L77)
