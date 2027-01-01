# A Lean counterexample for inexact Sinkhorn value iteration

[Question 003](README.md) · [Lean library](../../lean/SinkhornMarkov.lean) · [Catalogue](../../CONTENTS.md)

**The proposed polynomial bound in the effective horizon and $\log(1/\varepsilon)$ fails.**
On a fixed pair of two-state chains with discount $\gamma=1/2$, the error after $N$ policy updates is at least
$$
\frac{1}{12(N+2)}.
$$
This holds for every initial pair, every positive learning-rate schedule, every sequence of positive finite sweep counts, and arbitrary initial value tables. It covers both the averaged-occupancy output and the rounded last policy.

[The main file](../../lean/SinkhornMarkov.lean) uses the paper's convention $K=N+1$, which counts the independent initial policy. The theorem `no_polylog` says that for every real polynomial $p$, for all sufficiently small $\varepsilon>0$, **every** $N\le p(\log(1/\varepsilon))$ gives error greater than $\varepsilon$. At discount $1/2$ the effective horizon is the constant $2$. The tuning parameters may depend on the requested accuracy.

## Counterexample

From either state, each chain moves to each of its two states with probability $1/2$. Give the first chain labels $(7/20,1)$ and the second labels $(0,3/5)$. The absolute label differences are
$$
C=\begin{pmatrix}7/20&1/4\\1&2/5\end{pmatrix}.
$$
The cheapest entry is $(0,1)$. Matching both marginals forces an equal mass on $(1,0)$, the most expensive entry. More precisely, any feasible next-state plan has off-diagonal entries $z,z$ and expected cost $3/8+z/2$. The synchronous plan has $z=0$ and minimizes cost at every history. The optimal unnormalized discounted cost at initial pair $s$ is therefore $C_s+3/8$.

## Why additional sweeps do not help

1. The initial plan has all four entries $1/4$. Inductively, the current plan $F_n$ is independent of the current state pair. After one Bellman–Sinkhorn sweep the table has the form $C_s+a_i$, where $i$ is the pinned next coordinate. Every further sweep has the same form. A common factor cancels in equation (10), leaving the plan $F_n(t)\exp(-\eta_n C_t/2)$ normalized to row or column sums $1/2$. An exact inner fixed point exists and yields the same update.
2. Write $w_n=F_n(0,1)$ and let $u_n$ be the diagonal neighbor in the line being normalized. With $q_n=\exp[-\eta_n(C_{\rm neighbor}-C_{01})/2]\le1$,
   $$
   w_{n+1}=\frac{w_n}{2(w_n+q_n u_n)},\qquad
   \frac1{w_{n+1}}\le 2+\frac1{w_n}.
   $$
   The inequality uses $u_n\le1/2$ from the previously enforced marginal. Since $w_0=1/4$, every one of the first $K$ plans has $w_n\ge1/[2(K+1)]$.
3. Conditioning the mean discounted occupancy gives a positive weighted average of these entries at each state. Algorithm 3 retains at least a third of each entry. Each clipping retains at least half. If a row initially weighs more than $3/4$, clipping it leaves at most $3/4$ total mass, so the column clipping retains at least two thirds. Otherwise the first clipping already retains two thirds. The final correction is nonnegative.
4. Feasibility now forces $z\ge1/[6(K+1)]$ at every state. Each future stage therefore incurs expected excess cost at least $1/[12(K+1)]$. Their discount weights sum to $\sum_{t\ge1}2^{-t}=1$. Thus achieving $\varepsilon$ requires $K\ge1/(12\varepsilon)-1$.

There is a second obstruction. If every $\eta_n\ge r>0$, then $q_n\le e^{-r/20}$. The recurrence preserves $w_n\ge(1-e^{-r/20})/4$. The returned error is at least $(1-e^{-r/20})/24$ for every $K$. This includes a fixed positive learning rate. The inverse-accuracy lower bound above also applies when the step sizes approach zero.

## Formalization map

| File | Main results |
| --- | --- |
| [Model](../../lean/SinkhornMarkov/Model.lean) | `strict` is the explicit instance. `tied` is a second example. `Feasible` specifies both transition marginals. |
| [Iteration](../../lean/SinkhornMarkov/Iteration.lean) | `run` implements the warm-started two-table algorithm. `run_policy` derives its state-independent recurrence. |
| [Exact](../../lean/SinkhornMarkov/Exact.lean) | `exact_exists` and `exact_matches_sweeps` compare fixed points with finite sweeps. |
| [SlowEntry](../../lean/SinkhornMarkov/SlowEntry.lean) | `bridge_step`, `slow_entry` and `persistent_entry` prove the scalar bounds. |
| [Rounding](../../lean/SinkhornMarkov/Rounding.lean) | `rounded_feasible` and `rounded_retain` verify the clipping and rank-one correction. |
| [Output](../../lean/SinkhornMarkov/Output.lean) | `flat_flow_iff` solves discounted flow. `output_bound` treats both output rules. |
| [Value](../../lean/SinkhornMarkov/Value.lean) | `contraction`, `greedy_gap`, `value_gap` and `distance_eq` give Bellman evaluation and optimality. |
| [History](../../lean/SinkhornMarkov/History.lean) | `transport` optimizes over next-pair conditional laws at all finite joint histories. `discounted_summable`, `stationary_value` and `transport_eq` justify using stationary values. |
| [Main](../../lean/SinkhornMarkov.lean) | `error_lower`, `policy_error_lower`, `fixed_m_lower`, `persistent_error`, `necessary_rounds` and `no_polylog`. |

The history formulation uses the finite sum over the successors at each step and an absolutely convergent series of expected stage costs. It avoids measure-theoretic construction of a probability space on infinite paths. The policy loss at the exact optimal continuation value is at least $1/[24(K+1)]$. This is why an approximate policy-iteration argument cannot get the proposed rate by shrinking the inner evaluation error alone.

## Scope and references

The iteration follows [Calo et al., arXiv:2406.04056v2](https://arxiv.org/pdf/2406.04056v2), equations (6) and (10), Algorithm 1, and Appendix E.2, Algorithm 3. The theorem concerns the paper's exact final evaluation of a rounded coupling. The paper's Theorem 2 has an inverse-square accuracy dependence with a horizon-dependent and run-length-dependent step size. The lower bound is compatible with that result.

[Jia and Lan, arXiv:2604.06039v2](https://arxiv.org/pdf/2604.06039v2), Section 3, analyze value mirror descent with a different policy update and restart scheme. The counterexample concerns the alternating marginal projection used in Sinkhorn value iteration. It makes no claim about other algorithms for this transport problem.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh SinkhornMarkov
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/SinkhornMarkov/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
