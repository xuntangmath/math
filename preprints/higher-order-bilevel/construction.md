# A polynomial separation with exact lower initialization

[Question 010](README.md) · [Proof guide](proof.md) · [Main theorem](../../lean/HigherOrderBilevel/Separation.lean#L67)

This note explains the Lean theorem [`no_polylog_upper_bound`](../../lean/HigherOrderBilevel/Separation.lean). The proof uses exact initialization throughout. The independent result about unrestricted initialization is described in the [proof guide](proof.md#independent-result-for-unrestricted-initialization).

## Claim and parameters

Fix any **finite** $p\ge 3$. Consider [Chen, Ji and Zhang, Definitions 2.1 and 2.4–2.9](https://arxiv.org/html/2511.22331v5#S2), with Euclidean norms, deterministic queries, both values and gradients, and optionally the two lower Hessian products with one direction per call. There is a sequence of problems with fixed global derivative and gap budgets, $y^*(0)=0$, condition budget $\kappa\to\infty$ and tolerance $\varepsilon\to0$, on which the required number of calls divided by $\kappa^{13/6}\varepsilon^{-5/3}$ grows polynomially. All dimensions grow polynomially in $\kappa$. This rules out a uniform bound with fixed powers of logarithms in those parameters for the general strongly convex lower class. The lower objectives here are nonlinear. The argument leaves open the initialized quadratic subclass and the optimal general rate.

The construction combines the nested quadratic bridges of [Chen, Ji and Zhang, Sections 3 and 4](https://arxiv.org/html/2511.22331v5#S3) with the compensated scalar response idea of [Zhang et al., arXiv:2610.03633v3](https://arxiv.org/abs/2610.03633v3). The key change is to put the nonconvex potential in a scalar coordinate of the lower response. Its contribution to the lower objective has a small multiplier. Truncating the potential at two scales gives uniform global derivative bounds while preserving its derivative at every possible near-stationary point.

Choose an integer $n\ge2$ and put
$$
 m=n^p,\qquad \lambda=nm,\qquad \beta=1/\lambda,\qquad
 T=\lambda^2m^2,\qquad J=(T-1)m+1,\qquad K=Tm(m+1).
$$
The $J$ active blocks contain $T$ distinguished coordinates. We pad with $m-1$ further blocks to give $Tm$ blocks, each with $m+1$ orthogonal directions. We use the same ordered frame in both copies of $\mathbb R^d$, where $d=4K+2$. In Lean, block $(i,j)$ has index $(i-1)m+j$ with $1\le i\le T$ and $0\le j<m$. All constants below are independent of $n$, the dimension and the method. Constants in derivative estimates may depend on $p$.

## A quadratic form on a path

Write $a=(a_0,\ldots,a_m)$, set $w_0=w_m=1/\sqrt m$ and $w_i=1$ otherwise, and define
$$
 B(a)=\sum_{i=0}^{m-1}(w_{i+1}a_{i+1}-w_i a_i)^2.
$$
We will use
$$
 B(a)\le4\|a\|^2,\qquad
 \|a\|^2\le 6(a_0^2+m^2 B(a)).
 \tag{1}
$$
For the first bound, use $(b-c)^2\le2b^2+2c^2$ and count incidences. For the second, telescoping and Cauchy–Schwarz give $(w_i a_i)^2\le 2a_0^2/m+2m B(a)$. Sum with weights $w_i^{-2}$, whose sum is $3m-1$.

## The scalar potential

Fix a smooth odd nondecreasing function $\sigma$ equal to the identity on $[-2,2]$, constant on each tail outside $[-3,3]$, with $0\le\sigma'\le1$. Integrating a smooth even cutoff taking values in $[0,1]$ gives such a function. In particular $|\sigma(u)|\le\min(3,|u|)$. Set
$$
 P(t)=3t^4-8t^3+16,\qquad P_m(t)=P(m\sigma(t/m)).
$$
Since $P'(t)=12t^2(t-2)$ and $P(2)=0$, $P_m\ge0$. Its derivative is nonpositive for $t\le2$ and nonnegative for $t\ge2$. On $[-3,3]$ we have $P_m=P$ and $P_m'=P'$. For all $t$, $tP_m'(t)\ge-192$, since a negative product is possible only in $[0,2]$. For any $T$ orthonormal coordinate readings $a_i$ of a vector $u$ define
$$
 H(u)=T^{-1}\sum_{i=1}^T P_m(\lambda a_i(u)),\qquad
 \theta(v)=1000\sigma(v/1000),\qquad
 \alpha(u)=\theta(H(u))-16 .
 \tag{2}
$$
Thus $\alpha(0)=0$, $|\alpha|\le3016$, and $\theta'=1$ if all $|\lambda a_i|\le3$, since $P(t)\le475$ there.

For $2\le k\le p+2$ the expansion of $P(m\sigma(t/m))$ gives $\sup|P_m^{(k)}|\le C_k m^{4-k}$. For unit directions $v_1,\ldots,v_k$ the sum $\sum_i\prod_j|a_i(v_j)|$ is at most one by Cauchy–Schwarz on the first two factors and Bessel's inequality. Hence
$$
 \|D^k H\|\le C_k\lambda^k m^{4-k}/T=C_k n^{k-2}.
 \tag{3}
$$
For a unit vector $v$, Taylor's inequality in both directions gives $|DH(u)[v]|\le H(u)+C_2/2$ because $H\ge0$. Hence $DH$ is uniformly bounded when $H\le3000$. Where $H>3000$, the outer cutoff is locally constant. The chain rule now gives the bounds used in [ResponseBounds.lean](../../lean/HigherOrderBilevel/ResponseBounds.lean),
$$
 \max_{k=1,2}\|D^k\alpha\|\le A_p,\qquad
 \|D^k\alpha\|\le A_p n^k\quad(0\le k\le p+2).
 \tag{4}
$$
For the first bound apply the chain rule through order two. For the second, bound each derivative of the inner function of order $j$ by $(A n)^j$ wherever the cutoff varies. Products contributing at order $k$ have total order $k$.

## Primitive objectives and exact response

Choose an ordered orthonormal family $U_{j,l}$ for $0\le j<Tm$, $0\le l\le m$, ordered first by $j$, then by $l$. The upper variable is $x\in\mathbb R^d$. The lower variable is $(u,s)\in\mathbb R^d\times\mathbb R$. Write $u_{j,l}=\langle U_{j,l},u\rangle$, $x_j=\langle U_{j,0},x\rangle$, and $u_\perp$ for the component orthogonal to the family. Use $a_i(u)=u_{(i-1)m,0}$ in (2). Define
$$
 G_0(x,u)=\frac{\|u_\perp\|^2}{2m^2}
 +\frac12\sum_{j=0}^{Tm-1}\left(\frac{u_{j,0}^2}{m^2}+B(u_{j,\cdot})\right)
 -\sum_{j=0}^{Tm-1}x_j u_{j,0}.
$$
By (1), the $u$ Hessian lies between $I/(6m^2)$ and $5I$, and the mixed block has norm at most one. Completing the squares in $u_{j,0}$ and setting every bridge difference to zero gives the unique minimizer
$$
 z_j=m^2 x_j,\qquad u_{j,0}^*=u_{j,m}^*=z_j,\qquad
 u_{j,l}^*=z_j/\sqrt m\quad(0<l<m),\qquad u_\perp^*=0 .
 \tag{5}
$$

Let $q(s)=D\sigma(s/D)$ with a fixed $D$ large enough that $q$ is the identity on $[-3016,3016]$ and $3016\|q''\|_\infty\le1/2$. For a small fixed $\delta>0$, set
$$
 g(x,u,s)=G_0(x,u)+\frac{\delta}{m^2}C(u,s),\qquad
 C(u,s)=\tfrac12(s^2+\alpha(u)^2)-q(s)\alpha(u).
 \tag{6}
$$
Twice $C$ equals $s^2-q(s)^2+(q(s)-\alpha(u))^2\ge0$, with zero at $s=\alpha(u)$. In particular the response has the vector part (5) and $s^*=\alpha(u^*)$. Both vanish at $x=0$.

For global strong convexity, (4) implies $\|C_{uu}\|,\|C_{us}\|\le A$ for an absolute $A\ge1$, and $C_{ss}\ge1/2$. Thus for a direction $(v,b)$ the quadratic form of $D^2 C$ is at least $-(A+4A^2)\|v\|^2+b^2/4$, by Young's inequality. Choose $0<\delta\le1/3$ with $\delta(A+4A^2)\le1/12$. The lower strong convexity modulus is at least $c_g/m^2$ with $c_g=\delta/4$. This proves uniqueness as well. For $2\le k\le p+2$, the product rule and (4) give $\|D^k C\|\le A_k n^k$ globally. All required derivatives of $g$ of orders two through $p+2$ are uniformly bounded since $n^{p+2}/m^2=n^{2-p}\le1$.

For the upper objective write $b_j=1/\sqrt m$ when $m$ divides $j$ and $b_j=1$ otherwise. Set
$$
 \begin{aligned}
 Q_u(u)={}&\sum_{j=0}^{J-2}(b_{j+1}u_{j+1,0}-b_j u_{j,m})^2\\
 &+m^{-2}\left[\sum_{i=1}^T a_i(u)^2+(a_1(u)-\beta)^2+a_T(u)^2\right],\\
 f(x,u,s)={}&\sqrt{1+Q_u(u)}+q(s).
 \end{aligned}
 \tag{7}
$$
By the incidence count in (1), the degree-two part of $Q_u$ on a vector $v$ is at most $7\|v\|^2$. The Lean proof counts the two boundary costs as paths with linear interpolation, as detailed in [OuterBounds.lean](../../lean/HigherOrderBilevel/OuterBounds.lean). Polarization gives $\|D^2 Q_u\|\le28$, and derivatives above order two vanish. Fix $u$ and write $r=\sqrt{1+Q_u(u)}\ge1$. Taylor's inequality at $u\pm rv$ for unit $v$ and nonnegativity give $r|DQ_u(u)[v]|\le Q_u(u)+14r^2\le15r^2$. Thus $R(y)=(1+Q_u(y))/r^2$ has $R(u)=1$ and $\|D^kR(u)\|\le(28/r)^k$ for all $k\ge1$. Applying the chain rule to $r\sqrt{R(y)}$ uses derivatives of the scalar square root only at $1$ and gives a bound $C_k r^{1-k}\le C_k$. The summand $q(s)$ has bounded derivatives at all orders. Mean value estimates now give every required Lipschitz bound for $f$ and $g$.

## Hypergradient at arbitrary points

Substitute (5) into (7). Use $Z_i=z_{(i-1)m}$, $t_i=\lambda Z_i$, and ghost values $t_0=1$, $t_{T+1}=0$. The hyperobjective is $F(x)=\Psi(z)$, where
$$
 \begin{aligned}
 Q(z)&=\sum_{i=1}^{T-1} B(z_{(i-1)m},\ldots,z_{im})
       +m^{-2}\left[\sum_i Z_i^2+(Z_1-\beta)^2+Z_T^2\right],\\
 \Psi(z)&=\sqrt{1+Q(z)}+\theta\left(T^{-1}\sum_i P_m(t_i)\right)-16 .
 \end{aligned}
 \tag{8}
$$
The initial value is $\sqrt{1+1/T}$ and $\Psi\ge1-16$. Hence the initial gap is at most 17. To see nonconvexity, take a direction that varies only the last distinguished coordinate $t_T=t$, with linear interpolation in the weighted coordinates and all other distinguished coordinates zero. For $0\le t\le2$, the restricted objective is
$$
 h(t)=\sqrt{1+(1+3t^2)/T}+(P(t)-16)/T.
$$
The bounds $\sqrt{1+a}\le1+a/2$ for $a\ge0$ and $\sqrt{1+4/T}\ge1+1/T$ give $2h(1)\ge2-8/T>2-9/T\ge h(0)+h(2)$. Orthonormality gives $\|\nabla F(x)\|=m^2\|\nabla\Psi(z)\|$.

We prove that $Z_T=0$ implies $\|\nabla\Psi\|>c/(\lambda m^2)$ for $c=10^{-6}$. Here $z$ comprises the $J$ active coordinates. First, (1) on the $T-1$ paths gives $\|z\|\le\sqrt6 m\sqrt Q$. Differentiating along $z$ gives
$$
 \langle\nabla\Psi,z\rangle
 \ge\frac{Q+\beta(Z_1-\beta)/m^2}{\sqrt{1+Q}}-192
 \ge\frac{Q-\sqrt Q}{\sqrt{1+Q}}-192 .
$$
For $Q\ge10^6$ the last expression is greater than $\sqrt Q/4$, so the gradient bound follows. This step covers arbitrarily large queries.

Now let $Q<10^6$, write $\rho=1/\sqrt{1+Q}>1/1001$, and suppose $\|\nabla\Psi\|\le c/(\lambda m^2)$. For each $i$ take a direction $h_i$ with value one at $Z_i$, zero at all other distinguished coordinates, and linear interpolation in the **weighted** coordinates on each bridge. It has squared norm at most $1+2(m-1)/m\le3$. On a bridge, the weighted direction differences are constant, so the derivative of the sum of squared differences telescopes at every $z$, even when the bridge itself is far from linear. With $H=T^{-1}\sum_i P_m(t_i)$ this gives
$$
 \left|\rho(3t_i-t_{i-1}-t_{i+1})+\theta'(H)P_m'(t_i)\right|
 = \lambda m^2 |D\Psi(z)[h_i]|
 \le 2c < \rho/64 .
 \tag{9}
$$
A minimum below $-1/64$ would make the expression inside the absolute value at most $-\rho/64$. A maximum above 2 would make it at least $2\rho$. Thus all $t_i$ lie in $[-1/64,2]$, which forces $\theta'(H)=1$ and $P_m'=P'$ there.

Starting with $t_0=1$, suppose $t_{i-1}\ge1$ and $t_i<1$. If $t_i<0$, (9) fails because $t_{i+1}\ge-1/64$ and $P'(t_i)\le0$. For $0\le t_i<1$ the left expression before absolute values, divided by $\rho$, is at most
$$
 3t_i-1+1/64-12t_i^2\le 3/16-1+1/64<-1/64 .
$$
This contradicts (9) again. Induction forces $t_T\ge1$, proving the claim.

## Oracle and separation

Order the $K$ directions as above, starting at index zero. Suppose a query's three vector parts $x,u,v_u$ are orthogonal to all directions starting with index $k$. Its scalar parts $s,v_s$ are arbitrary. The reply is unchanged if the directions strictly after $k$ are replaced by zero vectors in the coordinate formulas. To evaluate the formulas on a truncated family, use $\|u\|^2-\sum_{j,l} u_{j,l}^2$ for $\|u_\perp\|^2$.

Indeed all quadratic terms couple adjacent vector coordinates or are diagonal, and the only linear source in the upper residuals is at index zero. Thus their values, gradients and lower Hessian products need at most index $k$. This also handles the square root by the chain rule. For $H$, an undisclosed coordinate contributes the same value $P_m(0)$, its first derivative vanishes since $P_m'(0)=0$, and its Hessian applied to $v_u$ vanishes by orthogonality. In Lean, the gradients agree along the entire lower probe line. Differentiating this equality gives the Hessian products. The scalar compositions and products in (6) therefore preserve equality of replies, including all mixed products.

The first vector of the last active block has index
$$
 N=(J-1)(m+1)=(T-1)m(m+1).
$$
For each call $k=0,\ldots,N-1$, choose direction $k$ orthogonal to its predecessors and all three vector parts of every query so far, including the current one. Reply using the truncated formulas. Once the output is fixed, choose directions $N,\ldots,K-1$ orthogonal to that output, all query vectors and all earlier directions. This takes at most $K-1+3N+1<d$ orthogonality constraints per direction. The completed single instance reproduces every reply. It has $Z_T=0$ at every queried upper variable and at the output, so all these points have gradient norm greater than $\varepsilon=c/\lambda$.

Choose a common fixed smoothness budget $L_p^\circ\ge1$ dominating the above derivative bounds, and take $\kappa=L_p^\circ m^2/c_g$. The gap and all smoothness budgets are fixed for this $p$. The exact response at the origin is zero, even if supplied to the method. The call count satisfies
$$
 N\ge\tfrac12 n^2m^6,\qquad
 \kappa^{13/6}\varepsilon^{-5/3}
 = (L_p^\circ/c_g)^{13/6}c^{-5/3} n^{5/3}m^6.
$$
Along this sequence the lower bound also reads $\Omega_p(\kappa^2\varepsilon^{-2})$. The ratio to the proposed expression is at least a positive constant depending only on $p$ times $n^{1/3}$. Since $m=n^p$, this dominates every fixed power of the logarithms of $\kappa,1/\varepsilon$ and the dimension. The separation is a joint-parameter statement along this sequence. It gives no different exponent of $1/\varepsilon$ at fixed $\kappa$.
