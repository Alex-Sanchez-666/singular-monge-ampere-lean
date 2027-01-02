# Growth, planar asymptotics and density at the median

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Overview](README.md) · [Proof guide](GUIDE.md) · [Statement index](CORRESPONDENCE.md)

[Growth rates](#which-growth-rates-are-possible) · [Planar case](#why-is-the-planar-case-special) · [Density limits](#what-does-the-quantile-limit-say-about-density) · [Oscillating density](#what-if-the-density-keeps-oscillating)

## Which growth rates are possible?

Let $U$ be an entire convex solution with $U(0)=\min U=0$. Write $M_U(R)$ for its maximum on the sphere of radius $R$. For a sufficiently small relative error in the density, [the Liouville theorem](P21481/Liouville.lean) gives two mutually exclusive possibilities.

| Case | Conclusion |
|---|---|
| [Radial estimate](P21481/RestoreDensityBounds.lean) | The potential and all supporting slopes stay within a scale-invariant error of the radial model. The error is linear in the density tolerance. |
| [Faster growth](P21481/NormalizedAlternatives.lean) | The logarithmic growth exponent is $1+1/k$ for $1\le k<d$. The longest axes of the dual sections select a unique limiting $k$-plane $V$. |

For the exact equation, the normalized profile converges locally uniformly,

$$
\frac{U(Rx)}{M_U(R)}\longrightarrow \lvert P_V x\rvert^{1+1/k}.
$$

For **every** $D>0$, the [radial model](P21481/ExactDensity.lean) realizes $k=d$ with $V=\mathbb R^d$. For $k<d$, [one can prescribe the plane](P21481/RealizeFastDensity.lean). In particular, $k=1$ gives a quadratic profile along a chosen line. [Read the proof in four steps](GUIDE.md#growth-and-rigidity)

## Why is the planar case special?

**[Planar theorem](P21481/PlaneLogAsymptotic.lean) · proved in phase 1.** For a nonradial normalized entire solution of the exact equation in dimension two, there are a unit vector $e$ and a constant $c_U>0$ such that

$$
\frac{\log R}{R^2}U(Rx)\longrightarrow c_U\langle x,e\rangle^2
$$

locally uniformly in $x$. The factor $\log R$ distinguishes the planar case from a pure quadratic scaling.

The limiting subspace is a line. Choose $x$ along that line and $y$ perpendicular to it. The partial Legendre transform replaces $x$ by the slope $p=U_x(x,y)$ while keeping $y$ fixed.

| Question | Proof |
|---|---|
| Why choose this line? | [Axis rotation](Claims.md#growth-perpendicular-to-the-limiting-line) controls every transverse slope, even far from the origin. |
| Where does the classical equation come from? | [Interior regularity and the density formula](Claims.md#the-equation-away-from-zero) determine the absolute Hessian determinant for $z\ne 0$. |
| Can we recover $x$ from $p$? | [Invert the slope](P21481/PlaneCoordinatesExist.lean) even at $y=0$, then [differentiate the transform](Claims.md#the-partial-legendre-transform) away from that axis. |
| How do the boundary terms disappear? | [Integrate on strips](Claims.md#the-green-identity-on-a-strip), [approach the axis](Claims.md#approaching-the-singular-axis) and [control the tails](Claims.md#absolute-convergence-on-the-half-plane). |

**[Planar Green identity](Claims.md#the-planar-green-identity).** For every $P>1$, the difference of the two kernel derivatives pairs to zero with the nonlinear remainder $F$.

```math
\int_0^\infty\!\int_{\mathbb R}(\Phi_P'-\Phi_1')F\,dp\,dy=0.
```

### Where does the logarithm come from?

Write $A(P)$ for the axial moment and $A_P(y)$ for its smoothing at height $y$. For large $P$, split the integral at $H=P\sqrt P$ and $b=P^2/(4c)$.

| Height | Contribution | Proof |
|---|---|---|
| Below $H$ | The nonlinear flux gives $A(P)\log(H/(P A(P)))$ up to order $A(P)$. | [Low heights](Claims.md#the-low-height-term-from-the-profile) |
| From $H$ to $b$ | The smoothed moment contributes $A(P)\log(b/H)$ up to the same error. | [Moment comparison](Claims.md#comparing-the-two-kernel-scales) |
| Above $b$ | Subtracting the two smoothed moments leaves an absolutely integrable tail. | [Tail estimate](P21481/PlaneTailIntegral.lean) |

The two logarithms add, so $H$ drops out. The [combined estimate](Claims.md#adding-the-height-integrals) gives $A(P)\log(P/A(P))+O(A(P))$ for these three terms.

### Why does the balance contain a factor of two?

The reference kernel has parameter one. To subtract its contribution, set $s=2\sqrt{cy}$. Then $dy/y=2 ds/s$. The [fixed-scale estimate](Claims.md#subtracting-the-reference-kernel) shows that this substitution costs only a bounded error. After subtraction the [moment calculation](P21481/PlaneMomentBalance.lean) gives

```math
A(P)\log\frac{P}{A(P)}-2\int_1^P A(s)\,\frac{ds}{s}+O(1+A(P)).
```

### Does the nonlinear error accumulate?

No. Above the splitting height, the [absolute error at height $y$](Claims.md#integrating-the-nonlinear-error) is at most a constant times $y^{-25/24}$. Its integral stays bounded uniformly for $P\ge 1$, including the reference parameter.

The [reference flux below height one](Claims.md#one-inverse-map-for-all-kernels) is absolutely integrable. One fixed inverse map works for every kernel parameter.
### The logarithmic balance

For nonradial entire solutions of the planar equation, [the resulting theorem](P21481/PlaneEntireLogBalance.lean) gives a constant $C>0$ such that for all sufficiently large $P$,

$$
\left|A(P)\log\frac{P}{A(P)} - 2\int_1^P A(s)\frac{ds}{s}\right|
\le C(1+A(P)).
$$

The [proof of the balance](Claims.md#the-logarithmic-balance) uses the phase 1 literature hypotheses.

### How fast does the moment grow?

The [section diameter estimate](Claims.md#the-axial-lower-bound-from-sections) supplies the lower bound needed by the [differential inequality](Claims.md#from-the-balance-to-a-limit). For every aligned frame, [the moment limit theorem](P21481/PlaneEntireMomentLimit.lean) gives a constant $b>0$ with

$$
\lim_{P\to\infty}\frac{A(P)}{\log P}=2b.
$$

To [return to the potential](Claims.md#the-planar-logarithmic-asymptotic), choose $P=M_U(R)/R$. At this scale the inverse slope divided by $R$ converges to $u/2$ at input $Pu$. Integrating this limit determines the normalization of $M_U(R)$ and hence the locally uniform limit above.

### How thin are the planar sections?

For the dual section $K_t=\{p:U^*(p)\le t\}$ the diameter and the length of the perpendicular slice grow at different rates. The [change of scale](P21481/PlaneSectionProfile.lean) gives the locally uniform limit

```math
\frac{U(\sqrt{t\log t}\,x)}{t}\longrightarrow 2c_U\langle x,e\rangle^2.
```

The [dual length scale](P21481/PlaneSectionScale.lean) is $\sqrt{t/\log t}$. The [diameter theorem](P21481/PlaneEntireExactDiameter.lean) gives the first conclusion of the transverse corollary with the same constant as in the planar theorem,

$$
\frac{\mathrm{diam} K_t}{\sqrt{t/\log t}}\longrightarrow 4\sqrt{2c_U}.
$$

[Why the factor four?](Claims.md#diameter-of-planar-dual-sections) The [projection of the dual domain](Claims.md#why-no-projection-is-bounded) onto any line is unbounded.

The [transverse corollary](P21481/PlaneTransverseCorollary.lean) gives the length of the central slice perpendicular to the same axis $e$,

$$
\big|K_t\cap (\mathbb R e)^\perp\big|_1\asymp_U(\log t)^2.
$$

One logarithm comes from [summing the radial mass of disjoint balls](Claims.md#the-logarithmic-contribution-to-planar-section-volume). The other comes from [dividing by the squared diameter](Claims.md#the-transverse-length).

## What does the quantile limit say about density?

Let $m=Q(0)$, $s=a^{1/d}$ and $\omega_d$ be the volume of the unit ball. Extend $p$ by zero off its open convex support $X$. For $b>0$, the [tangent theorem](P21481/MedianTangent.lean) gives an equivalence along any sequence $a\downarrow0$.

**Density.** Against every compactly supported $L^1$ test function,

```math
p(m+s\,\cdot)-b\,\mathbf{1}_{(X-m)/s}\longrightarrow 0.
```

**Quantiles.** Uniformly on compact sets, with value zero at the origin,

$$
\frac{Q(ax)-m}{s}\longrightarrow (b\omega_d)^{-1/d}\|x\|^{1/d-1}x.
$$

Either condition forces $m\in X$. The rescaled central regions [converge in Hausdorff distance](Claims.md#geometry-of-a-radial-tangent) to the closed ball of radius $(b\omega_d)^{-1/d}$, and their [conditional laws converge weakly](Claims.md#the-limiting-conditional-law) to uniform volume on it.

If the average of $|p-b|$ on $X\cap B_r(m)$ tends to zero, [the conclusions hold along the full limit](Claims.md#the-tangent-at-the-median) as $a\downarrow0$.

[Density to quantiles](P21481/MedianTangentForward.lean) · [Quantiles to density](P21481/MedianTangentConverse.lean) · [Why image volumes converge](Claims.md#why-the-subgradient-image-volumes-converge)

## What if the density keeps oscillating?

Suppose $1-\delta\le p/b\le 1+\delta$ almost everywhere on the support near the median. For sufficiently small $\delta$, the median lies inside the support, every rank in the open unit ball is attained, and

$$
\limsup_{a\downarrow0}\ \sup_{\|\theta\|=1}
\left\|\left(\frac{b\omega_d}{a}\right)^{1/d}
(Q(a\theta)-m)-\theta\right\|\le C_d\delta.
$$

The [proof](Claims.md#small-density-contrast) allows oscillation at every scale. The size of the neighbourhood does not enter the bound.

**Can the full range follow from good scales alone?** Yes. The [oscillation corollary](P21481/MedianOscillation.lean) gives $F(X)=B$ when

```math
\liminf_{r\downarrow0}\ \inf_{b\in\mathbb R}
\frac{\int_{X\cap B_r(m)} |p(y)-b|\,dy}{|X\cap B_r(m)|}=0.
```

The best constant may vary with the radius. [Selecting a common limiting value](Claims.md#vanishing-lower-mean-oscillation) makes it possible to apply the tangent theorem along one sequence.
