# Unconditional stability implies averagedness in splittings

[Catalogue](../../CONTENTS.md#family-006) · [Proof guide](proof.md) · [Main theorem](../../lean/SplittingStability.lean#L66)

## Problem statement

> For frugal splitting methods with minimal lifting for n≥3 operators (maximal monotone plus cocoercive), does unconditional stability alone imply that the matrix V equals θ times M transposed, i.e. that the method is averaged?

## Where it comes from

[Splitting the Forward-Backward Algorithm: A Full Characterization](https://arxiv.org/abs/2504.10999) — Åkerman et al., arXiv 2025

## Counterexample

A frugal splitting with three maximal monotone operators is unconditionally stable. On a solvable scalar instance, two pairs of inputs force contradictory strict norm inequalities in any Hilbert metric.

The obstruction to averagedness survives invertible linear changes of state. Proportionality of the two matrices alone depends on the coordinates.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`SplittingStability.counterexample`](../../lean/SplittingStability.lean#L66)
- [`SplittingStability.implication_false`](../../lean/SplittingStability.lean#L87)
