# Low-rank sum of squares in Lean 4

[Question 007](README.md) · [Lean library](../../lean/LowRankSOS.lean) · [Catalogue](../../CONTENTS.md)

**The rank-three guarantee is false in both settings.** For a ternary quartic the example is a second-order saddle. For a real symmetric matrix polynomial the example is a nonglobal local minimum. Both targets are strictly positive in the appropriate sense and both admit zero loss with the same factor width.

[LowRankSOS.lean](../../lean/LowRankSOS.lean) contains the three counterexample theorems and the literal negations of the corresponding universal statements. Each uses real coefficients. Rank means the number of squares, or equivalently the number of columns in a polynomial matrix factor. All columns can vary.

| Lean namespace under LowRankSOS | Factor space | Squared output norm | Result |
|---|---|---|---|
| Ternary | Three homogeneous quadratics in three variables | Sum of squares of 15 monomial coefficients | Loss 1 at a second-order saddle, minimum 0 |
| MatPoly | A $2\times3$ polynomial matrix of degree at most 2 | Sum of squared Frobenius norms of the five coefficient matrices | Loss 48,584 at a local minimum, minimum 0 |
| Family | A $2\times r$ polynomial matrix of degree at most $r-1$, for every $r\ge3$ | A positive definite inner product chosen for each width | Positive loss at a local minimum, minimum 0 |

The third theorem rules out a fixed width independent of degree that would work for **every** inner product. The proof does not classify larger widths for the standard coefficientwise Frobenius norm. It makes no assertion about all widths at one fixed degree.

## Second-order criticality

[Core.lean](../../lean/LowRankSOS/Core.lean) defines second-order criticality by requiring $f\in C^2$, $Df(u)=0$ and $D^2f(u)[v,v]\ge0$ for every $v$. Both derivatives are Mathlib Fréchet derivatives. Spurious means that global optimality on the entire factor space fails. The proof converts exact line expansions to these derivatives and also proves the second-order necessary conditions for any smooth local minimum.

## Ternary quartic

Take

$$
u=(2x^2,xy,2y^2),\qquad
p=4x^4+x^2y^2+4y^4+z^4.
$$

The residual is $-z^4$. The triple $(2x^2-2y^2,3xy,z^2)$ gives an exact fit. For any perturbation $v$, put $L=2\sum_i u_i v_i$ and let $a_i$ be the coefficient of $z^2$ in $v_i$. The first variation vanishes since $L$ has no $z^4$ term. The coefficients of $x^2z^2,xyz^2,y^2z^2$ in $L$ are $4a_1,2a_2,4a_3$. Consequently

$$
\tfrac12 D^2 f_p(u)[v,v]
=\|L\|^2-2\sum_i a_i^2
\ge 14a_1^2+2a_2^2+14a_3^2.
$$

Along $u+t(2yz,-4xz,0)+t^2(-4z^2,0,-z^2)$ the loss equals $1-34t^4+256t^6+289t^8$. Adding $tz^2$ to the first component alone gives $1+14t^2+t^4$. Thus there are both higher and lower values arbitrarily close to the candidate.

[Ternary.lean](../../lean/LowRankSOS/Ternary.lean) proves the polynomial evaluation identity, exact fit and curvature bound. [Descent.lean](../../lean/LowRankSOS/Descent.lean) proves both failures of local extremality.

## A positive definite matrix target with the standard coefficient norm

Use $s=1-t$ and set

$$
U(t)=\begin{pmatrix}32&320s&1600s^2\\0&0&0\end{pmatrix},\qquad
V(t)=\begin{pmatrix}32+1600s^2&0&0\\0&7+8t+7t^2&5-5t^2\end{pmatrix}.
$$

The target $P=VV^\top$ is positive definite for every real $t$. Its lower diagonal entry is $q=74+112t+112t^2+112t^3+74t^4$. The loss at $U$ is $\|q\|^2=48584$.

Write the candidate first row as $A$. For any rows $a,b$, direct expansion gives

$$
f_P(a,b)-f_P(A,0)
=\|a a^\top-A A^\top\|^2 + 2 Q_a(b)+\|b b^\top\|^2,\qquad
Q_a(b)=\|a b^\top\|^2-\langle q,b b^\top\rangle .
$$

If $b_i=\alpha_i+\beta_i t+\gamma_i t^2$, the pairing is $112\sum_i b_i(1)^2-38\sum_i(\alpha_i^2+\gamma_i^2)$. Applying Cauchy–Schwarz to three linear measurements of $Ab^\top$ gives the rational bound

$$
Q_A(b)\ge \sum_i\big(\alpha_i^2+\gamma_i^2+b_i(1)^2\big).
$$

The right side is positive for nonzero $b$. Compactness of the unit sphere gives $Q_a(b)\ge0$ for all $b$ when $a$ is near $A$. This proves local minimality. A separate line expansion verifies the Hessian in all 18 variables.

See [MatrixModel.lean](../../lean/LowRankSOS/MatrixModel.lean), [MatrixBound.lean](../../lean/LowRankSOS/MatrixBound.lean) and [MatrixExample.lean](../../lean/LowRankSOS/MatrixExample.lean).

## Arbitrary matrix factor width

Write $r=n+3$ and $d=r-1$. Use interpolation at $0,\ldots,d$ to parameterize every polynomial of degree at most $d$. Write $\ell_j$ for the cardinal polynomial equal to one at $j$ and zero at the other nodes. Set

$$
A=(2,t,2t^2,\ell_3,\ldots,\ell_d),\qquad
q=\ell_0^2,\qquad P=\operatorname{diag}(A A^\top,q).
$$

The candidate has rows $A,0$. The exact fit has first row $(2-2t^2,3t,0,\ell_3,\ldots,\ell_d)$ and second row $(0,0,\ell_0,0,\ldots,0)$. These targets are positive semidefinite and become singular at nodes $1,\ldots,d$.

For polynomials of degree at most $2d$, write $E(h)=\sum_{k=0}^{2d}h(k)^2$ and $T_s(h)=s^2h(0)-\sum_{j=1}^d h(j)$. For a sufficiently small fixed $s>0$, use the squared norm

$$
\|H\|_s^2=E(H_{11})+2s^2E(H_{12})+T_s(H_{22})^2+
 E(H_{22}-H_{22}(0)q).
$$

The formalization constructs a Mathlib real inner product on the whole bounded-degree output space. In particular, $T_s(q)=s^2$ and the last term controls the complement of the line through $q$.

The potentially negative part of the loss change is $2s^2 Q_{s,a}(b)$, where $Q_{s,a}(b)=E(a b^\top)-T_s(b b^\top)$. At the auxiliary parameter $s=0$,

$$
Q_{0,A}(b)=E(A b^\top)+\sum_{j=1}^d\sum_i b_i(j)^2.
$$

If this vanishes, every $b_i$ is a multiple of $\ell_0$. Since $A b^\top=0$ as a polynomial and the entries of $A$ are linearly independent, all these multiples vanish. Compactness on the unit sphere in the second row gives positivity for sufficiently small positive $s$ and nearby $a$. The candidate is then a local minimum of loss $s^4$.

See [RankModel.lean](../../lean/LowRankSOS/RankModel.lean), [RankNorm.lean](../../lean/LowRankSOS/RankNorm.lean), [RankFamily.lean](../../lean/LowRankSOS/RankFamily.lean) and [InnerProduct.lean](../../lean/LowRankSOS/InnerProduct.lean).

## Scope and sources

[Legat, Yuan and Parrilo, §8](https://arxiv.org/pdf/2205.11466v2) suggest extending the univariate result at the Pythagoras number. This motivates rank three for ternary quartics and for two-row polynomial matrices.

[Blekherman, Sinn, Velasco and Zhang, Theorem 1.1 and Examples 3.2–3.3](https://arxiv.org/pdf/2411.02208v2) already answer the general rank-three question negatively. The ternary proof adapts their construction. The matrix proofs use the idea of a vanishing second row and give explicit same-width SOS targets. The project makes no priority claim.

## Check this proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
./verify.sh LowRankSOS
```

The cache step is needed only on a fresh setup. The [audit](../../lean/checks/LowRankSOS/Audit.lean) reports theorem dependencies. The [kernel replay](../../lean/checks/Replay.lean) checks the local declarations again using just the external imports. See the [verification notes](../../lean/README.md) for details.
