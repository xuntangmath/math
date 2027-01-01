# Higher-order smooth bilevel oracle complexity

[Question 010](README.md) · [Construction](construction.md) · [Lean library](../../lean/HigherOrderBilevel.lean) · [Catalogue](../../CONTENTS.md)

**The proposed joint rate fails for the general nonconvex–strongly-convex class.** The Lean theorem [`no_polylog_upper_bound`](../../lean/HigherOrderBilevel/Separation.lean#L67) rules it out for every fixed finite order $p\ge3$, including problems with a known exact lower minimizer $y^*(0)=0$. The proof is a lower bound against every deterministic algorithm in the specified oracle model.

The [detailed construction](construction.md) gives the functions and the estimates. The [root module](../../lean/HigherOrderBilevel.lean) imports the entire development. The result uses the function and oracle definitions of [Chen, Ji and Zhang, Section 2](https://arxiv.org/html/2511.22331v5#S2). Their [Theorem 4.2](https://arxiv.org/html/2511.22331v5#S4.SS2) gives a lower bound using a quadratic lower objective. The separation here uses a nonlinear strongly convex lower objective. Both lower bounds can hold simultaneously.

## Statement

Fix $p\ge3$. There is a common finite derivative budget $M\ge1$, fixed before choosing the method, dimension or tolerance. For every $B>0$, every integer $r\ge0$, every $\kappa_0$ and every $\varepsilon_0>0$, some $d$, $\kappa>\kappa_0$ and $0<\varepsilon<\varepsilon_0$ make the following call budget insufficient.
$$
 \left\lceil B\left(1+\log\kappa+\log(1/\varepsilon)+\log d\right)^r
 \kappa^{13/6}\varepsilon^{-5/3}\right\rceil.
$$
Each method can depend on all these parameters. Its queries can be arbitrary functions of the preceding replies. Even if success means that **one of the queried upper points or an extra free output** is $\varepsilon$-stationary, each method fails on a single fixed instance. The [definition of solvability](../../lean/HigherOrderBilevel/Separation.lean#L24) places the quantifiers in this order.

* The upper variable is $x\in\mathbb R^d$ and the lower variable is $y=(u,s)\in\mathbb R^d\times\mathbb R$. The [class](../../lean/HigherOrderBilevel/Membership.lean#L31) requires globally $M$-Lipschitz derivatives of $f$ at orders $0,\ldots,p$ and of $g$ at orders $1,\ldots,p+1$. The primitives are $C^\infty$. Only the specified finite orders have budgets uniform across the sequence.
* The lower strong convexity modulus is $M/\kappa$. The proof uses $\|u\|_2^2+s^2$ for the squared lower norm. For joint Lipschitz estimates Lean uses the maximum product norm on $(x,u,s)$. This is stronger than the Euclidean estimate since the Euclidean unit ball is contained in the maximum-norm unit ball, and the maximum norm of a displacement is at most its Euclidean norm. Stationarity uses the actual Euclidean gradient of $x\mapsto f(x,y^*(x))$.
* The initial gap is at most $17$. The [midpoint inequality fails](../../lean/HigherOrderBilevel/Nonconvex.lean#L60) for the hyperobjective. Existence, uniqueness, and $y^*(0)=0$ are part of the checked result.
* Each [oracle call](../../lean/HigherOrderBilevel/InitializedOracle.lean#L18) receives $(x,y,v)$ and returns $f,g,Df,Dg$ and $D^2g[(0,v),\cdot]$. These differentials encode both full gradients and both lower Hessian-vector products for the same direction. Euclidean duality identifies these replies with their vector representations. Ignoring the products gives a first-order method.

## Where the polynomial gap comes from

The [quantitative theorem](../../lean/HigherOrderBilevel/Separation.lean#L38) chooses fixed $M,C\ge1$ for each $p$. For any integer $n\ge2$, let
$$
 m=n^p,\quad T=(nm)^2m^2,\quad d=4Tm(m+1)+2,\quad
 \kappa=Cm^2,\quad \varepsilon=10^{-6}/(nm).
$$
The budget $N=(T-1)m(m+1)\ge n^2m^6/2$ fails. The proposed expression equals $C^{13/6}10^{10}n^{5/3}m^6$. Their ratio is at least a constant times $n^{1/3}$. The three logarithms above are each $O_p(\log n)$. Equivalently, the required call count is $\Omega_p(\kappa^2\varepsilon^{-2})$ **along this sequence**.

The lower response carries a clipped quartic potential in a scalar coordinate. Multiplying its contribution to the lower objective by a small constant times $m^{-2}$ preserves uniform smoothness. The upper function reads the scalar without that attenuation. Weighted paths of length $m$ link the distinguished coordinates through the lower and upper objectives. A deterministic method can be forced to reach at most one new direction per call. A discrete maximum principle then shows that stationarity requires a nonzero coordinate at the far end of the paths.

This refutes a uniform joint upper bound. The proof leaves open the optimal general rate, the initialized quadratic subclass, and finer asymptotics at a fixed $\kappa$ with an accuracy threshold allowed to depend on $\kappa$. An oracle returning entire higher derivative tensors or exact hypergradients and randomized methods are outside the theorem.

## Lean verification

From the repository root, run

```sh
cd lean
lake exe cache get
./verify.sh HigherOrderBilevel
```

The [audit](../../lean/checks/HigherOrderBilevel/Audit.lean) prints the oracle model, the types of the main theorems and their axiom dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the library against its external imports. See the [verification guide](../../lean/README.md) for details.

| Part of the proof | Lean entry points |
| --- | --- |
| Primitive objectives, minimizer and reduction | [Primitives](../../lean/HigherOrderBilevel/Primitives.lean), [Gap](../../lean/HigherOrderBilevel/Gap.lean) |
| Uniform smoothness and strong convexity | [Membership](../../lean/HigherOrderBilevel/Membership.lean#L67), [Strong](../../lean/HigherOrderBilevel/Strong.lean), [ResponseBounds](../../lean/HigherOrderBilevel/ResponseBounds.lean), [RootBound](../../lean/HigherOrderBilevel/RootBound.lean) |
| Hypergradient on the entire hidden hyperplane | [Propagation](../../lean/HigherOrderBilevel/Propagation.lean), [Margin](../../lean/HigherOrderBilevel/Margin.lean), [Euclidean](../../lean/HigherOrderBilevel/Euclidean.lean#L67) |
| Oracle equality and completion of the orthonormal frame | [InitializedOracle](../../lean/HigherOrderBilevel/InitializedOracle.lean), [Count](../../lean/HigherOrderBilevel/Count.lean#L83) |
| Powers, logarithms and the final quantifiers | [Rate](../../lean/HigherOrderBilevel/Rate.lean), [Logarithms](../../lean/HigherOrderBilevel/Logarithms.lean), [Separation](../../lean/HigherOrderBilevel/Separation.lean) |

## Independent result for unrestricted initialization

[`no_uniform_budget`](../../lean/HigherOrderBilevel/LowerBound.lean#L74) rules out any finite dimension-independent budget that depends only on the displayed class parameters when the initial lower distance is unbounded. This separate construction uses a quadratic lower level, all derivative budgets equal to one, gap at most one, $\kappa>4$ and $\varepsilon<1/2$. For any $N$ it hides a coordinate of the lower solution whose effect on the hypergradient has norm $1/2$. The initial distance grows exponentially with $N/\sqrt\kappa$. [Radius.lean](../../lean/HigherOrderBilevel/Radius.lean) quantifies the resulting logarithmic cost in that distance. The main initialized theorem above is independent of this observation.

## Provenance

The construction draws on the nested chains of [Chen, Ji and Zhang](https://arxiv.org/abs/2511.22331v5) and the scalar compensation construction of [Zhang et al.](https://arxiv.org/abs/2610.03633v3).
