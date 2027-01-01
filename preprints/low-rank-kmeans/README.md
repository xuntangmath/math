# Critical points of low-rank K-means lie near the planted clustering

[Catalogue](../../CONTENTS.md#family-008) · [Proof guide](proof.md) · [Main theorem](../../lean/KMeans/Counterexample.lean#L61)

## Problem statement

> Problem: the nonnegative Burer–Monteiro K-means SDP at rank r=O(K), under a Gaussian mixture with separation above the SDP exact-recovery threshold. Claim: every approximate second-order critical point lies near the planted partition matrix. Paper B's sqrt(n)-rank argument is the wrong tool.

## Where it comes from

The comparison concerns sparsity or low rank. The two papers share four references.

**Paper A · Optimization on manifolds**

[Scalable Second-order Riemannian Optimization for $K$-means Clustering](https://arxiv.org/abs/2509.21675) — Xu et al., ICLR 2026

This paper and four others in this group assume sparsity or low rank. The question asks whether every approximate second-order critical point at rank $O(K)$ lies near the planted partition above the exact-recovery threshold.

**Paper B · Transformers and language models**

[LoRA Training in the NTK Regime has No Spurious Local Minima](https://arxiv.org/abs/2402.11867) — Jang, Lee & Ryu, ICML 2024

Four papers in this neighboring group require the assumption. Paper B avoids it. Its LoRA result excludes spurious local minima in the NTK regime at rank $r\gtrsim\sqrt{N}$.

**Related work**

[Statistically Optimal K-means Clustering via Nonnegative Low-rank Semidefinite Programming](https://arxiv.org/abs/2305.18436) — Zhuang et al., ICLR 2024

The full paper establishes linear convergence of a primal-dual method in the exact recovery regime. It leaves open the location of all second-order critical points.

## Counterexample

A partition with $K-1$ singleton clusters gives an exact second-order KKT point far from the planted clustering. The point persists even on Gaussian samples for which the semidefinite program uniquely recovers the planting.

The hard nonnegativity example works for every factor width at least $K$. The separate logarithmic barrier example requires a barrier large enough relative to the signal.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`KMeans.counterexample`](../../lean/KMeans/Counterexample.lean#L61)
- [`KMeans.Mixture.gaussian_counterexample`](../../lean/KMeans/Gaussian.lean#L27)
