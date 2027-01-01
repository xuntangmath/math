# Large-step logistic GD on near-homogeneous networks

[Question 009](README.md) · [Lean library](../../lean/DeepLogistic.lean) · [Catalogue](../../CONTENTS.md)

The proposed two-sided rate fails for every depth $M\ge 2$. The main result
is a counterexample for each fixed $\eta>0$, with the exact asymptotic
constant. A second example rules out a positive risk cutoff uniform over
all parameter vectors.

## Main results in Lean

Open [DeepLogistic.lean](../../lean/DeepLogistic.lean) for the two negations. All
names below are in the DeepLogistic namespace.

| Declaration | What it proves |
| --- | --- |
| [no_rate_threshold](../../lean/DeepLogistic.lean) | Even a threshold $\delta\exp(-C\|w\|^{M-1})$ cannot give the proposed rate on the first trajectory. |
| [counterexample](../../lean/DeepLogistic/Counterexample.lean) | The threshold is attained, risk strictly decreases, a modified margin strictly increases, and the rate fails after every restart. |
| [risk_equivalent](../../lean/DeepLogistic/Counterexample.lean) | The ratio of the logistic risk to the formula below tends to one. |
| [near_homogeneous and hessian_bound](../../lean/DeepLogistic/Model.lean) | Global bounds on Euler error, score, gradient and Hessian norm. |
| [no_descent_threshold](../../lean/DeepLogistic.lean) | No scalar cutoff uniform over starting points guarantees even one step of descent in the second example. |
| [TwoPaths.no_uniform_threshold](../../lean/DeepLogistic/Overshoot.lean) | For every positive cutoff, a single step can take the risk from below it and below $\log 2$ to above $\log 2$. |

## The rate counterexample

Use one observation $(x,y)=(1,1)$ and $M$ independently trained scalar
linear layers with a fixed output shift $b$. Define

$$
f_b(w)=\prod_{i=1}^M w_i+b,\qquad
L(w)=\log(1+\exp(-f_b(w))),\qquad w_0=(1,\ldots,1).
$$

The choice $b=0$ gives an exactly homogeneous network. For $b=1$ it is
genuinely non-homogeneous. The Euler error is $-Mb$ for every $w$.
The bounds in Definition 1 of [Cai et al. (2025), v2](https://arxiv.org/pdf/2502.16075v2)
hold with $p(r)=M|b|r$ and $q(r)=r^M+|b|$. The score is smooth and its
Hessian has operator norm at most $M(M-1)\|w\|^{M-2}$ for $M\ge2$.
If a positive-degree separation offset is desired, adding $r^2$ to $p$
preserves the bounds for $M\ge2$. Any resulting offset of degree at most
$M-1$ is bounded above by $Cr^{M-1}$ for sufficiently large $r$.

[Model](../../lean/DeepLogistic/Model.lean) differentiates the full vector loss and
proves that ordinary GD preserves equality of the weights. Their common
value satisfies

$$
x_{t+1}=x_t+\frac{\eta x_t^{M-1}}{1+\exp(x_t^M+b)}.
$$

[Dynamics](../../lean/DeepLogistic/Dynamics.lean) proves that $x_t$ strictly increases
to infinity and that the risk strictly decreases to zero. For every
$\delta>0$ and fixed real $C$, eventually
$L(w_t)<\delta\exp(-C\|w_t\|^{M-1})$. In particular, taking $C=0$ handles
any positive scalar threshold.

[Potential](../../lean/DeepLogistic/Potential.lean) uses exact difference quotients to show

$$
H(x)=\frac{\exp(x^M+b)}{x^{2M-2}},\qquad
H(x_{t+1})-H(x_t)\longrightarrow M\eta.
$$

Cesàro averaging gives $H(x_t)/t\to M\eta$. Taking logarithms gives
$\log t/x_t^M\to1$. Using $\log(1+u)/u\to1$ as $u\to0^+$,
[Rate](../../lean/DeepLogistic/Rate.lean) and [Counterexample](../../lean/DeepLogistic/Counterexample.lean)
give the sharp equivalent

$$
L(w_t)\sim \frac{1}{M\eta\,t(\log t)^{2-2/M}}.
$$

For $M=1$ this gives $1/(\eta t)$. For $M>1$, $tL(w_t)\to0$, which
precludes any eventual lower bound $c/t$ with $c>0$. For every fixed
entry index $s$, monotonicity gives $0<t L(w_{s+t})\le t L(w_t)$ for
$t>0$. Counting time from entry therefore leaves the obstruction intact.

[Margin](../../lean/DeepLogistic/Margin.lean) defines the normalized margin using
the inverse logistic loss $\psi(L)=-\log(\exp L-1)$. On one observation
this recovers the signed score. For every $A>0$ the modified margin

$$
\frac{\psi(L(w_t))-b-A\|w_t\|^{M-1}}{\|w_t\|^M}
= M^{-M/2}-\frac{A}{\sqrt M\,x_t}
$$

strictly increases to the same limit as $f_b(w_t)/\|w_t\|^M$. These
positive conclusions apply to this family of trajectories. The general
logistic theorem with a corrected rate and norm-dependent entry condition
is outside the scope of these counterexamples.

## The descent counterexample

[Overshoot](../../lean/DeepLogistic/Overshoot.lean) uses one positive observation
and a fixed three-layer network with two parallel paths,
$f(a,b,c,d,e,g)=abc+deg$. All six weights are trained. For a large
positive logit $q$, initialize at $(r^2-q,-1,1,r,r,1)$. The two path
products sum to $q$ for every $r$, so the risk can be made arbitrarily
small by choosing $q$. Fix $h=\eta/(1+\exp q)>0$. After one step the
new logit is

$$
-(r^2-q-h)\bigl(1-h(r^2-q)\bigr)^2
  +r^2(1+h)^2(1+hr^2).
$$

Dividing by $r^6$ gives a limit of $-h^2$ as $r\to\infty$. The new
logit is negative for some $r$, so the risk exceeds $\log 2$. This
example addresses only cutoffs uniform over all starting parameters.
It leaves open the possibility of descent from a norm-dependent entry
condition.

## Relation to the cited results

[Theorem 2.2 of Cai et al. (2024), v2](https://arxiv.org/pdf/2406.08654v2)
gives a two-sided $1/t$ rate in the near-degree-one logistic setting.
[Theorem 6.1 of Cai et al. (2025), v2](https://arxiv.org/pdf/2502.16075v2)
already treats arbitrary fixed positive steps for **exponential loss**
under a strong separation and smoothness condition. Its rate contains the
same logarithmic power as the logistic example above. The Lean proofs
derive their conclusions directly and import no theorem from either paper.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh DeepLogistic
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/DeepLogistic/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
