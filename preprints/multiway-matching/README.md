# Bounded regret for priority policies in multiway matching

[Catalogue](../../CONTENTS.md#family-001) · [Proof guide](proof.md) · [Main theorem](../../lean/Multiway.lean#L30)

## Problem statement

> For multiway matching where the static planning LP has a unique nondegenerate optimum with acyclic hypergraph support, show a static priority policy from the basic activities has bounded regret.

## Where it comes from

**December 2021**

[Greedy Algorithm for Multiway Matching with Bounded Regret](https://arxiv.org/abs/2112.04622) — Gupta, OR 2022

Beyond bipartite matching, do static priority policies based on the basic feasible activities of the static planning problem exist for general multiway matching and queueing networks?

> (2021a) also propose a priority policy for the case of bipartite matching based on the basic feasible activities: whether priority policies beyond the bipartite case are possible is an open research question.

**July 2022**

[On the Optimality of Greedy Policies in Dynamic Matching](https://doi.org/10.1145/3490486.3538323)

The abstract connects an acyclic residual network to hindsight optimality of greedy static priorities. It leaves unclear whether the result extends to the basic activities of a multiway hypergraph.

**September 2026**

[Constant Regret Primal-Dual Policy for Multiway Dynamic Matching](https://doi.org/10.1287/mnsc.2023.01668) — Management Sciences

This partial answer gives a primal-dual policy with constant regret. The question asks for static priorities among the basic activities.

**Proposed extension**

Find a static priority policy from the basic activities with bounded regret for multiway matching with a unique nondegenerate optimum and acyclic support.

## Counterexample

Five arrival types give a planning LP with a unique nondegenerate optimum and a tree as its support. Every static priority policy on the basic matches incurs expected regret of at least $t/80-4$ by time $t$.

The rule executes a feasible match from its menu when one is available. Policies that reserve items for future matches are outside this claim.

[Read the proof guide](proof.md) for the construction, the proof and the commands to check it.

### Lean declarations

- [`Multiway.counterexample`](../../lean/Multiway.lean#L30)
- [`Multiway.uniform_failure`](../../lean/Multiway.lean#L44)
