# Static prices for XOS auctions require polynomially many buyer blocks

[Question 002](README.md) · [Lean library](../../lean/XosStatic.lean) · [Catalogue](../../CONTENTS.md)

[Main theorems](../../lean/XosStatic.lean) · [Counterexample](../../lean/XosStatic/Family.lean) · [Block analysis](../../lean/XosStatic/Blocks.lean)

**The proposed logarithmic guarantee is false in the block model.** For each integer $k\ge 1$, a single finite two-buyer XOS auction has the following property. For all static prices, all online choices among utility maximizers, and all $t\le k$, the expected welfare satisfies

$$
\mathbb E[W_t]\le \left(1-\frac{1}{4096k^4}\right)\operatorname{OPT}_1.
$$

A universal copy budget $B\ge1$ attaining $1-\varepsilon$ therefore obeys $4096\varepsilon B^4\ge1$, or $B\ge \tfrac18\varepsilon^{-1/4}$. The Lean theorem `defeats_log` rules out even $A+C\log(1/\varepsilon)$ for any fixed nonnegative $A,C$, at arbitrarily small positive errors. The instance can depend on the budget. The result leaves the sharp exponent open.

## Model

We use the fixed arrival order in [Brustle et al., Section 5.2, arXiv:2402.11084v2](https://arxiv.org/pdf/2402.11084v2#page=20). One copy is one fresh block of buyers. All blocks share a single inventory with one unit of each item. Each buyer maximizes value minus the sum of item prices over all available bundles, including the empty bundle. The benchmark is the expected maximum over disjoint allocations to one block. Theorem 4 gives a sufficient $O(1/\varepsilon)$ budget for static prices. Theorem 3 allows the prices to change between blocks.

The formal model allows arbitrary real prices and arbitrary history-dependent online tie breaking. A buyer cannot know future draws. [Product.lean](../../lean/XosStatic/Product.lean) proves that the recursive expectation is the uniform average over all type sequences. It also verifies that finite mixtures of static prices and online policies preserve the bound. [Arnosti and Ma, arXiv:2108.12893v2](https://arxiv.org/abs/2108.12893v2) study random arrival with a selection quota, a different meaning of $k$.

## The auction

Let the quota be $r=512k^4$, the discount $\delta=1/(64k^2)$, and the grid have $b=8kr$ rows and $d=4k$ columns. There are $m=bd=16384k^6$ items. Every block has the following two buyers in order.

1. The first buyer has deterministic value $L(S)=(1-\delta)\min(r,|S|)$.
2. The second buyer independently draws a uniform function from rows to columns. Its graph $F$ contains one favourite item per row. The buyer has value
   $$
   H_F(S)=\max\{|S|,\;2\min(r,|F\cap S|)\}.
   $$

The two types have a product distribution. The first marginal is a point mass. A capped count is the maximum of additive clauses supported on at most $r$ eligible items. Both valuations are XOS. Giving everything to the second buyer attains $m$. If its additive clause determines value, disjointness bounds total welfare by $m$. Otherwise the two quotas bound it by $3r\le m$. Thus $\operatorname{OPT}_1=m$ exactly.

## Why fixed prices fail

Write $p(S)=\sum_{i\in S}p_i$. Call a second purchase $T$ **bulk** if $H_F(T)=|T|$, including ties. A non-bulk purchase contributes at most $2r$. Each first purchase contributes at most $r$.

**A non-bulk purchase limits future surplus.** Comparing a demanded $T$ with $T\cup S$ for any remaining $S$ gives

$$
|S|-p(S)\le H_F(T)-|T|\le r.
$$

A nonempty purchase by the next first buyer removes an item priced at most $1-\delta$. Adding this item back to any remaining $S$ makes the new bound strict. If the first buyer takes nothing, every price is at least $1-\delta$ and $|S|-p(S)\le m\delta=r/2$. The same strict bound holds initially whenever the first buyer buys fewer than $r$ items.

**Bulk at surplus below $r$ exposes a shortage.** The second buyer could obtain utility at least $r$ from any $r$ available favourites priced at most one. Hence at a bulk purchase with smaller surplus, fewer than $r$ of the $b$ favourites are available at such prices. At most $m-b+r$ items are then available at prices at most one. Each first or bulk purchase uses only items priced at most one. All other second purchases earn at most $2r$ each. Before the first bulk purchase, charge each complete block at most $3r$ and the current first buyer at most $r$. From the bulk purchase onward, charge ordinary items once against the $m-b+r$ affordable inventory and each later non-bulk purchase at most $2r$. The total is at most $m-b+r+3kr$. If no bulk purchase occurs, welfare is at most $3kr$.

**The remaining case loses the first buyer's discount.** The first buyer takes at least $r$ items and the second immediately makes a bulk purchase. Relative to one per item, they lose at least $\delta r$. All unsold items now cost at least one, since a cheaper item would strictly improve the bulk bundle. It remains to bound how much later buyers can recover, allowing them to exploit every tie.

Suppose $s$ items remain and let $C$ be those priced exactly one. A fresh first buyer takes nothing. A non-bulk purchase is worth at most twice the number of available favourites, whose expectation is $s/d$. A bulk purchase can use only $C$ and is possible only if $F\cap C=\varnothing$. Otherwise the buyer has a positive-utility singleton. The key counting bound is

$$
|C|\Pr[F\cap C=\varnothing]\le d.
$$

For each graph disjoint from $C$ and each marked item of $C$, change the graph in the marked row to hit that item. The new graph has exactly one hit. Recording the old column therefore permits recovery of the entire input. This injection proves the bound, including the case $C=\varnothing$.

Each later block has conditional expected welfare at most $2s/d+d$. With $s_0$ items left after the first block and at most $k$ further blocks, the total continuation is at most $2ks_0/d+kd\le s_0+kd$. Consequently

$$
\mathbb E[W_t]\le m-\delta r+kd=m-4k^2.
$$

The shortage case has an even smaller bound. Division by $m$ gives the claimed fraction. As a check, [the benchmark theorem](../../lean/XosStatic/Family.lean) also certifies one feasible block at uniform price $(1-\delta)/2$ with welfare $m-8k^2$.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh XosStatic
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/XosStatic/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
