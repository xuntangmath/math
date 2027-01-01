# A stable frugal splitting that is not averaged in any Hilbert norm

[Question 006](README.md) · [Lean library](../../lean/SplittingStability.lean) · [Catalogue](../../CONTENTS.md)

[The main Lean theorem](../../lean/SplittingStability.lean#L66) gives a negative answer for three maximal monotone operators and one cocoercive map. It also covers pure resolvent splitting by taking the forward map to be zero and omitting that evaluation.

The setting is [Åkerman, Chenchene, Giselsson and Naldi, arXiv:2504.10999v1](https://arxiv.org/abs/2504.10999v1), especially [Definition 2.3, Theorem 3.6 and Remark 4.2](https://arxiv.org/pdf/2504.10999v1). The two conclusions in the question are distinct.

* In the displayed coordinates, there is **no real scalar** $\theta$ with $V=\theta M^\top$.
* Even after **any invertible linear change of state**, the scheme fails to be averaged for one fixed, solvable scalar instance. The failure holds even if the metric can depend on the operators.
* In a second coordinate system the scheme satisfies $V_0=M_0^\top/14$ and is nonexpansive. Thus proportionality alone does not imply averagedness. This example leaves open a separate question about whether every stable scheme admits coordinates with *proportionality alone*.

## One step

Let $J_i=(I+A_i)^{-1}$ for any three maximal monotone graphs on a real Hilbert space. The forward map $C$ is arbitrary subject to
$\|C a-C b\|^2\le\langle a-b,C a-C b\rangle$, i.e. $\beta=1$ in (1.5).
Take the following matrices in (3.16).

$$
 M=\begin{pmatrix}-2&-3/2\\3&1/2\\-1&1\end{pmatrix},
 \qquad
 V=\frac17\begin{pmatrix}-2&3&-1\\-6&2&4\end{pmatrix}.
$$

Writing $w=Mz$ for $z=(p,q)$, [evaluate](../../lean/SplittingStability/Scheme.lean) is exactly

$$
\begin{aligned}
x&=J_1(w_1), & y&=J_2(w_2+x),\\
u&=C((x+2y)/3), & t&=J_3(w_3+x+y-u),\\
Tz&=z-V(x,y,t)^\top .
\end{aligned}
$$

Each oracle is called once. Only two Hilbert vectors persist, giving lifting $n-1$. The entries $(1,1)$ and $(2,1)$ of $V$ would force $\theta=1/7$ and $4/7$, respectively. A single $n=3$ example suffices to disprove a universal assertion for $n\ge 3$.

## A short obstruction valid for every Hilbert metric

Take $H=\mathbb R$, $J_1=I$, $J_2=J_3=\max(\cdot,0)$ and $C(s)=\max(s-1,0)$. Zero solves the inclusion. The same calculation works for $C=0$. Let $a=(1,0)$, $b=(0,2)$. [Lean checks both differences for the same map](../../lean/SplittingStability/Obstruction.lean).

$$
 T(a)-T(0)=-b,\qquad T(-a+b)-T(-a)=-a.
$$

For $T=(1-\alpha)I+\alpha N$, with $0<\alpha<1$ and $N$ nonexpansive in a Hilbert norm, every changed input difference strictly decreases in norm. This follows by expanding the squared norm of the convex combination. The two pairs above force both $\|b\|<\|a\|$ and $\|a\|<\|b\|$. The second comparison is based at $-a$, so this argument does not assert a periodic orbit.

In Lean, `AveragedIn L S` measures distances by $\|L(x-y)\|$ in a real inner product space. Quantifying over all injective linear $L$ includes every positive definite inner product on the two-dimensional state, including the usual Euclidean one.

## Why every solvable instance converges

The proof works in coordinates $z=(r+h,2(r-h))$. In these coordinates

$$
 M_0=\begin{pmatrix}-5&1\\4&2\\1&-3\end{pmatrix},\qquad
 (d,g)=\tfrac1{14}M_0^\top(x,y,t)^\top,
 \qquad (r^+,h^+)=(r-d,h-g).
$$

[The coordinate identities](../../lean/SplittingStability/Coordinates.lean) hold for every choice of operators. At a fixed point $d=g=0$ implies $x=y=t$, and summing the three graph values and $u$ gives zero. Conversely each solution and a decomposition of its zero yield an explicit fixed point in [Model](../../lean/SplittingStability/Model.lean).

For two evaluations, temporarily use each letter for the difference of the corresponding quantities. Put
$D=\|r\|^2+\|h\|^2-\|r-d\|^2-\|h-g\|^2$.
There are two complementary [energy bounds](../../lean/SplittingStability/Energy.lean).

1. Summing graph monotonicity and using cocoercivity gives
   $$\|g\|^2+\|u\|^2\le 14 D.$$
   Comparison with a fixed point bounds the orbit and gives $g_k\to0$ and convergence of $u_k$ in norm. Comparison of consecutive iterates gives a decreasing squared step length $\|d_k\|^2+\|g_k\|^2$. The first bound alone gives no direct control of $d_k$.
2. Write $x=t-2d+4g$ and $y=t+d+5g$. Weight the first two graph monotonicity inequalities by 4 and 5. Expanding and completing squares yields
   $$\|d\|^2\le120D+4000\|g\|^2+240\|h\|^2+80\langle g,r\rangle.$$
   For consecutive iterates $D$ is the drop in squared step length, $h=g_k$, $g=g_k-g_{k+1}$ and $r=d_k$. The right side goes to zero. Hence $d_k-d_{k+1}\to0$.

The norm of $d_k$ has a limit. For any fixed positive integer $m$, the difference between $m d_k$ and $r_k-r_{k+m}$ tends to zero. Boundedness of $r_k$ then bounds $m\lim_k\|d_k\|$ independently of $m$, so $d_k\to0$. See [Regularity](../../lean/SplittingStability/Regularity.lean).

Finally the state and first resolvent output are bounded. Along any weakly convergent subnet the three outputs have the same weak limit because $d_k,g_k\to0$. [Closure](../../lean/SplittingStability/Closure.lean) tests each graph at the proposed limiting input and sums the inequalities **before** passing to the limit. The quadratic terms with two weak factors cancel. The result identifies the limiting state as a fixed point and the limiting outputs as its solution. [Weak](../../lean/SplittingStability/Weak.lean) and [Convergence](../../lean/SplittingStability/Convergence.lean) use Banach–Alaoglu, the Riesz representation and the difference of squared distances to two fixed points to prove uniqueness of the weak limit, with no separability or finite-dimensional assumption.

[Minty](../../lean/SplittingStability/Minty.lean) proves resolvent existence by separation from the graph definition of maximality. It also constructs maximal monotone graphs for the test resolvents. No splitting or convergence theorem from the paper is taken as an axiom.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh SplittingStability
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/SplittingStability/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
