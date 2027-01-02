# Phase 2 · Removing literature assumptions

[Paper](https://arxiv.org/abs/2612.45031) · [Phase 1 snapshot](https://github.com/Alex-Sanchez-666/singular-monge-ampere-lean/tree/79338906d356f9d7daca672b9a42eac2ddced0f4) · [Statement index](CORRESPONDENCE.md) · [Sources of assumptions](GUIDE.md#what-is-assumed)

## What has changed?

[Results by paper number](CORRESPONDENCE.md) · [Checked signatures](verification/phase2-types.txt) · [Original hypotheses by result](#signature-map)

| Input removed | Reason | Where the stronger statement is used |
|---|---|---|
| [Supporting slope decomposition](P21481/ContactSumProof.lean) | Separate the strict epigraph from an affine graph. The separating functional splits the restricted slope into a global slope and an outer normal. | 13 entries, including the [range theorem](P21481/RangeClosed.lean#L22) and [continuation along a ray](P21481/RayClosed.lean#L10) |
| [Zero-boundary comparison](P21481/ZeroComparisonProof.lean#L81) | Strictly enlarge the comparison function on a region compactly contained in the domain. Its slope image would have both greater mass and smaller or equal mass. The argument uses positive dimension. | 14 entries, including [growth](P21481/GrowthExpansion.lean), [rigidity](P21481/GrowthExpansion.lean), [fast solutions](P21481/FastExpansion.lean) and [planar asymptotics](P21481/PlaneExpansion.lean) |
| [Differentiability away from zero](P21481/FullSupportClosed.lean#L10) | On the whole space the normal can be taken to be zero. Singleton subgradients give differentiability directly. | Full-support homeomorphism for a given convex transport |
| [Existence of the Alexandrov measure](P21481/EntireMeasureProof.lean) | Exhaust the domain by closed balls. The [gradients of the truncated conjugates](P21481/EntireInverseSelector.lean) eventually recover the contact point for almost every slope. [Push Haar measure forward](P21481/EntireMassOfInverse.lean) on the slope image. Compact slope images give local finiteness. | [Small density contrast](P21481/MedianExpansion.lean), with the same uniform constants and quantifier order |
| [Weak continuity on the whole space](P21481/EntireWeakLimit.lean) | Truncate the conjugates on a shared compact set. Unique maximizers give [convergence of inverse gradients](P21481/CompactPushLimit.lean). A [common bound](P21481/SharedSlopeBound.lean) on slopes permits dominated convergence for compact tests. | [Corollary 6.5](P21481/CylinderIntrinsic.lean) and both [fast growth constructions](P21481/FastExpansion.lean) |
| [Stability on an open ball](P21481/BallStabilityProof.lean) | Use the [same local limit](P21481/LocalAlexandrovLimit.lean) on each smaller ball. The measures agree there for all sufficiently late indices. Exhaustion gives the identity on every Borel subset of the original ball. | [Theorem 1.2 and Proposition 6.6](P21481/FastExpansion.lean) |
| [Second differentiability almost everywhere](P21481/ExpansionProof.lean) | [Parametrize the slope graph](P21481/MintyGraph.lean) by the sum of point and slope. Rademacher’s theorem and [the critical image estimate](P21481/RegularPreimages.lean) give an invertible derivative at the relevant preimages. [Expand all nearby slopes](P21481/AeSlopeExpansion.lean), then [sum secant errors](P21481/QuadraticOfSlopes.lean) to recover the quadratic term. | 18 statements across [projection](P21481/ProjectionExpansion.lean), [dimension](P21481/DimensionExpansion.lean), [growth](P21481/GrowthExpansion.lean), [fast solutions](P21481/FastExpansion.lean), [the median](P21481/MedianExpansion.lean) and [the plane](P21481/PlaneExpansion.lean) |
| [Brunn–Minkowski for open sets](P21481/BrunnMinkowskiProof.lean) | [Rescale to equal volumes](P21481/BMNormalize.lean). For boxes apply weighted AM–GM to each side length. [Cut the two sets](P21481/BMStep.lean) so that the lower bounds on the two pieces add. [Approximate from within](P21481/BMApproximation.lean) and [transfer to any Haar measure](P21481/BMCoordinates.lean). | 17 of the preceding 18 statements, including [the plateau lemma](P21481/ProjectionBrunn.lean), [axis splitting](P21481/DimensionBrunn.lean) and [growth](P21481/GrowthBrunn.lean). The ball lemma does not need this input. |
| [Spherical harmonic separation](P21481/SphericalSeparationProof.lean) | [Test the angular Laplacian on powers](P21481/PowerAngularPair.lean) and correct the first nonzero moment to obtain an eigenfunctional. | 13 statements across [modes](P21481/ModesSpherical.lean), [growth](P21481/GrowthSpherical.lean), [median](P21481/MedianSpherical.lean) and [planar asymptotics](P21481/PlaneSpherical.lean) |
| [Scalar Brascamp–Lieb](P21481/ScalarBLProof.lean) | Bound the variance by a midpoint cost and [compute its limit](#scalar-variance). | 19 statements including [vector variance](P21481/VectorBL.lean), [the ball lemma](P21481/BallBL.lean) and [growth](P21481/GrowthBL.lean) |
| [Zero-boundary Dirichlet existence](P21481/DirichletProof.lean) | [Minimize a functional on slope space](#dirichlet-existence) and identify the slope image measure by testing both signs of each variation. | 14 statements, including [fast growth](P21481/FastDirichlet.lean), [replacement](P21481/ReplacementDirichlet.lean) and [rigidity](P21481/GrowthDirichlet.lean) |
| [Both linear Schauder estimates](P21481/SchauderProof.lean) | [Freeze the coefficients](#schauder-estimates) and compare averages at different scales and centers. | 12 statements across [replacement](P21481/ReplacementLinearEstimates.lean), [growth](P21481/GrowthLinearEstimates.lean), [median estimates](P21481/MedianLinearEstimates.lean) and [planar asymptotics](P21481/PlaneLinearEstimates.lean) |

Four [median results](P21481/MedianExpansion.lean) use both the slope decomposition and zero-boundary comparison. The contrast result also uses the measure construction. The two fast growth statements each use both continuity results. The twelve rows account for **33 stronger statements**. A single statement may use several inputs. Expansion on subspaces and on their subspaces counts once per statement. Read the remaining hypotheses in each signature. In particular the existence of a suitable transport and its uniqueness are separate questions.

The [source comparison](scripts/check_reductions.py) checks that deleting just the listed hypotheses gives the new explicit declarations, up to whitespace. Lean also checked their proofs and printed their types. The first 71 types match phase 1 byte for byte. The next 29 entries contain the first increment. Five more cover the inverse, the measure construction and the stronger contrast theorem. The next 13 cover weak continuity, stability on balls and three applications. The fourth increment gives ten results on second differentiability and 18 applications. The fifth adds 26 results on Brunn–Minkowski and 17 applications.

## Work order

1. **Convex analysis and transport.** The first batch covers the slope decomposition, range and full-support regularity. Existence and uniqueness are proved for arbitrary target probability laws. All 18 transport applications now have versions starting directly from the law.
2. **Comparison and measures.** Zero-boundary comparison is proved. The whole-space measure is constructed. Weak continuity on the whole space and fixed-measure stability on balls are proved. The [Dirichlet problem](#dirichlet-existence) is solved for the prescribed neighborhood data.
3. **Projected equation.** Second expansion is proved, including on subspaces. Open-set Brunn–Minkowski is proved for the stated containing set. The scalar inequality is proved and the vector variance lemma now follows without an external variance estimate.
4. **Regularity and growth.** Both [linear Schauder estimates](#schauder-estimates) are proved. The remaining inputs are [Alexandrov interior regularity](P21481/AlexandrovInteriorHalf.lean) and [interior C² regularity for strictly convex solutions](P21481/StrictInteriorTwo.lean). Preserve the threshold before the solution and the density scale.
5. **Integration.** For each entry, compare the stronger type with its phase 1 counterpart, check its concrete objects, compile the affected closure and inspect axiom dependencies. Finish with an isolated build and manuscript review.

The order is a work plan. Independent inputs can proceed together. A new result counts only after its Lean proof and its application have been verified. Original theorem hypotheses on measures, dimensions and domains remain in force.

## Nonlinear interior regularity

**Open estimate.** Fix positive $a,b,H,s,T$. Let $D$ be an open convex domain with

$$
B_s(z)\subseteq D\subseteq B_T(z).
$$

For a convex Alexandrov solution with zero boundary values, density between $a$ and $b$ and half-Hölder constant at most $H$, seek a uniform bound on the Hessian and its half-Hölder seminorm in $B_{s/2}(z)$. The [Lean statement and both implications](P21481/InteriorSectionReduction.lean) fix the constant before the center, domain, solution and density. The original quantitative estimate follows by taking $z=0$, $s=1$ and $T=d+1$.

**Proved localization.** For the qualitative result, prescribe an arbitrary interior point $z$ of a strictly convex solution. Subtract a [supporting affine function](P21481/InteriorSectionTilt.lean). Strict convexity gives a positive gap on a small sphere around $z$. Cutting at an intermediate level gives an [open section with zero boundary values](P21481/InteriorSectionDomain.lean). Its closure stays inside the original ball. The [density is half-Hölder](P21481/InteriorSectionDensity.lean) there, and the [same measure equation](P21481/InteriorSectionLocal.lean) holds on every Borel subset of the section. Restriction preserves interior slopes and the affine subtraction translates the slope image.

The section contains a ball about the prescribed point, but its ratio of outer to inner radius need not satisfy the original dimension bound. Allowing independent radii avoids assuming that a normalization places the prescribed point in the central half-ball. Both original inputs remain open.

**Proved depth and slope bounds.** In positive dimension, fix the density bounds, the outer radius and $r>0$. There are [uniform positive constants](P21481/SectionUniformBounds.lean) $M,\delta,K$ such that $-M\le u\le 0$ throughout $D$. At every point with $B_{2r}(x)\subseteq D$ we have

$$
u(x)\le -\delta,\qquad \|p\|\le K\quad (p\in\partial u(x)).
$$

If the solution were too deep, [minimizing its affine tilts](P21481/SectionDepthContacts.lean) would force more slope mass than the upper density bound allows. If it were too close to zero at an interior point, [reflection and convexity](P21481/SectionSlopeDepth.lean) would confine nearby slopes to a ball of [insufficient mass](P21481/SectionInteriorGap.lean). These bounds require no continuity of the density. The second derivative estimate remains open.

**Compactness on varying domains.** With a common center and fixed inner and outer radii, [a subsequence of the depths](P21481/SectionCompactness.lean) extended by zero converges locally uniformly to a continuous function $G$. Its positive set is an open convex domain with the same ball inclusions. On that domain $-G$ is convex with zero boundary values.

The key boundary estimate is [a uniform interior radius](P21481/SectionDepthRadius.lean) wherever the depth exceeds a fixed positive threshold. The polar set contains a ball, and a long radius would force excessive slope mass. This gives [equicontinuity across the moving boundary](P21481/SectionExtensionAscoli.lean). Every [compact subset of the limit domain](P21481/SectionLimitCompact.lean) eventually lies in all domains along the subsequence, with uniform convergence of the original solutions there.

**Density bounds in the limit.** Write $D=\{G>0\}$ and $u=-G$. For every Borel set $A\subseteq D$, the [limit satisfies](P21481/SectionCompactnessMass.lean)

$$
a\,\mu(A)\le \mu\left(\bigcup_{x\in A}\partial u(x)\right)\le b\,\mu(A).
$$

On an interior compact set, [gradients of conjugates](P21481/SectionPushLimit.lean) represent the slope measures using a common bounded set of slopes. [Testing with continuous functions](P21481/SectionTestOrder.lean) preserves both inequalities. [Exhausting the domain](P21481/SectionLimitOrder.lean) then gives the bounds for arbitrary Borel subsets.

**Strict convexity.** Each [zero boundary solution](P21481/SectionStrictSolution.lean) and the [subsequential limit](P21481/SectionStrictCompactness.lean) are strictly convex. Suppose a supporting plane touches at two interior points. [One-sided localization](P21481/OneSided.lean) forces every exposed point of the closed contact set onto the boundary. The supporting plane vanishes there. [Testing the negative of its slope](P21481/SectionStrictSupport.lean) shows that its value at the original contact point must be nonnegative, contradicting the interior depth bound.

**Constant limit equation.** If the densities converge uniformly to $c$ on their respective domains, then the [limiting slope mass](P21481/SectionConstantLimit.lean) equals $c\,\mu(A)$ on every Borel subset $A$ of the limit domain. The proof applies the two-sided bounds to tails of the sequence and lets the error decrease to zero. Strict convexity and the constant equation still leave the second derivative estimates to prove.

**Uniform separation and small sections.** Fix $0<r<s/2$. For every $x$ in the inner half-ball and every supporting slope $p$ at $x$, consider the section

$$
S_h=\{y\in D : u(y)-u(x)-\langle p,y-x\rangle<h\}.
$$

There are constants $K,\delta>0$, independent of the solution, center and slope, such that for $0<h\le\delta$,

$$
B_{\min(s/4,h/K)}(x)\subseteq S_h,\qquad \overline{S_h}\subseteq B_r(x).
$$

The [inner inclusion](P21481/SectionUniformInner.lean) uses bounds on the slopes at both endpoints. For the outer inclusion, [translate the contact point](P21481/SectionRecenter.lean) to zero and use compactness. A vanishing [midpoint gap](P21481/SectionUniformMidpoint.lean) on the sphere would contradict strict convexity of the limit. Convexity [extends the separation](P21481/SectionUniformSeparation.lean) beyond the sphere. The [tilted solution](P21481/SectionUniformCut.lean) has zero boundary values on the section and preserves the equation on every Borel subset.

**Affine normalization and volume.** In dimension $d>0$, a [John chart](P21481/SectionJohnChart.lean) $T(y)=Ly+c$ sends a bounded open convex section into the closed ball of radius $d$ and its image contains the open unit ball. Scale the tilted solution by $t=|\det L|^{2/d}$. The [transformed equation](P21481/SectionChartDensity.lean) has density $f\circ T^{-1}$, since the slope and source volumes acquire the same factor. If the original section lies in a ball of radius $r$, the [half-Hölder constant](P21481/SectionChartHolder.lean) is at most $2H\sqrt r$.

The [normalized minimum](P21481/SectionNormalization.lean) has depth bounded above and away from zero and stays a uniform distance from the boundary. This holds even when the minimum lies away from the center of the John ellipsoid. The [volume identity](P21481/SectionChartVolume.lean) gives the following [uniform estimate](P21481/SectionUniformVolume.lean) for every sufficiently small section based in the inner half-ball, for every supporting slope.

$$
c_0 h^{d/2}\le \mu(S_h)\le C_0 h^{d/2}.
$$

**Blow-up at an interior point.** Fix any supporting slope at $x$ in the inner half-ball. For a uniform $0<\theta<1$ and every sufficiently small starting height $h$, the [sections shrink geometrically](P21481/SectionGeometricDecay.lean).

$$
S_{h\theta^n}(x,p)\subset B_{s 2^{-n}/4}(x).
$$

[Recenter each chart](P21481/SectionCenteredNormalization.lean) at $x$. The transformed densities approach $f(x)$ uniformly on the varying domains. The [blow-up theorem](P21481/SectionConstantBlowup.lean) gives a subsequence whose zero-extended depths converge locally uniformly. The negative of the limiting depth is strictly convex on its negative set, has minimum at the origin and satisfies the Alexandrov equation with density $f(x)$ on every Borel subset there. The [precise conclusion](P21481/SectionBlowupLimit.lean) records the charts and the subsequence explicitly. Interior second derivative estimates for these limits remain open.

**Quantitative replacement at each scale.** Write $t_i=h\theta^i$ and let $V_i$ be the solution after subtracting the supporting plane and $t_i$. On the same section the [finite-measure Dirichlet construction](P21481/SectionFiniteDirichlet.lean) together with [strict convexity](P21481/SectionStrictSolution.lean) gives a strictly convex replacement $w_i$ with zero trace and constant density $f(x)$. If $a$ is the lower density bound and $H$ the half-Hölder constant, the [comparison estimate](P21481/SectionRelativeError.lean) gives, from a [uniform starting index](P21481/SectionFrozenSequence.lean) onward,

$$
|V_i-w_i|\le 2t_i\varepsilon_i,\qquad
\varepsilon_i=\frac{H}{a}\sqrt{\frac{s}{4}2^{-i}}.
$$

The [errors are summable](P21481/SectionErrorSeries.lean). On the smaller section, [successive replacements](P21481/SectionFrozenDifferences.lean) satisfy

$$
|(w_i+t_i)-(w_{i+1}+t_{i+1})|\le t_i e_i,\qquad \sum_i e_i<\infty.
$$

The starting index and the sequence of bounds are uniform in the domain, solution, base point, supporting slope and starting height. Passing from this function estimate to estimates on Hessians remains open.

**Two successive sections in one chart.** For every sufficiently large $i$, [one affine map](P21481/SectionNormalizedReplacements.lean) sends the base point to zero and both sections into a fixed ball. If the normalized outer section contains the ball of radius $\delta$, convexity gives a [common inner ball](P21481/SectionNestedBall.lean).

$$
B_{\theta\delta}(0)\subset T_i(S_{i+1})\subset T_i(S_i)\subset B_{2d+1}(0).
$$

The map may depend on the pair. Both [transformed solutions](P21481/SectionPairTransport.lean) have the same constant density, and the normalized errors after restoring heights admit a uniform summable bound $E_i$. The [centered second differences](P21481/SectionPairSecondTest.lean) then differ by at most $4E_i$ throughout the common ball. If each second difference at step $q$ admits a quadratic approximation with remainder at most $Bq^3$, its directional coefficient differs from the other by at most $4E_i/q^2+2Bq$. Proving such remainder bounds for the constant-density solutions remains open.

**From differences to quotients.** The [normalized error](P21481/SectionNormalizedRate.lean) is bounded by $C2^{-i/2}$. In a common ball of radius $\rho$ use [steps](P21481/SectionStep.lean) $q_i=(\rho/2)(9/10)^i$. The centered second quotient in direction $y$ is

$$
Q_q(U,y)=\frac{U(qy)+U(-qy)-2U(0)}{q^2}.
$$

For the two solutions in each chart, [Lean proves](P21481/SectionSummableQuotients.lean) that the difference of their quotients is bounded in every unit direction by $e_i=4C2^{-i/2}/q_i^2$. The series converges because its ratio is $1/(\sqrt{2}(9/10)^2)<1$.

[Comparison of Hessians](P21481/SectionHessianTest.lean) is conditional. If both solutions are twice continuously differentiable on the closed ball of radius $q_i$ and each Hessian differs from its central value there by at most $Bq_i$, then their Hessians at zero differ in operator norm by at most $e_i+4Bq_i$. The proof uses a [cubic Taylor bound](P21481/SectionCubicError.lean) and the [Rayleigh quotient](P21481/SectionQuadraticControl.lean).

**Back in the original coordinates.** Let $J_i$ denote the Hessian of the $i$-th replacement at the base point. The [affine chain rule](P21481/SectionPullHessian.lean) gives a useful cancellation. If the normalized outer Hessian is bounded below by $\kappa I$ with $\kappa>0$, then the same quadratic form controls the distortion of both Hessians in the pair. The [relative estimate](P21481/SectionOriginalIncrement.lean) is

$$
\|J_{i+1}-J_i\|\le \frac{e_i+4Bq_i}{\kappa}\|J_i\|.
$$

[Summable relative errors](P21481/SectionRelativeConvergence.lean) give convergence with an explicit tail bound. The [application to replacements](P21481/SectionReplacementLimit.lean) remains conditional on the uniform oscillation and positivity bounds in [FrozenHessianBounds](P21481/SectionOriginalIncrement.lean). The next step removes the separate positivity assumption.

**Why a lower eigenvalue bound follows.** The remaining condition [FrozenOscillation](P21481/SectionEllipticityOfOscillation.lean) asks for local twice continuous differentiability and a uniform linear bound on the variation of the Hessian about the center for normalized constant-density solutions. The depth bound and the second difference at half the inner radius give a [uniform upper bound](P21481/SectionHessianUpper.lean) $K$ on the central Hessian. The [local determinant identity](P21481/SectionPointElliptic.lean) and convexity bound its smallest eigenvalue below by $a/K^{d-1}$.

For every small section, the [replacement error divided by height](P21481/SectionFrozenAccuracy.lean) tends uniformly to zero without any extra regularity assumption. Under the oscillation condition at the two normalization radii, the [limit theorem](P21481/SectionScaledLimit.lean) yields a symmetric positive definite matrix $P$ with $\det P=f(x)$. For the same sequence of heights, the [inner ball estimate](P21481/SectionSquareRootInner.lean) gives

$$
B_{c\sqrt{h_i}}(x)\subset S_{h_i}(x,p)
$$

for all sufficiently large $i$. Here $c>0$ may depend on the sequence.

**Identifying the limit.** Under the same kind of constant-density oscillation estimates at two fixed radii, the [Taylor remainder in the original coordinates](P21481/SectionTaylorRadius.lean) is at most $\eta\|v\|^2$ on a ball of radius $c_\eta\sqrt{h_i}$. The [choice of height](P21481/SectionMatchHeight.lean) puts every sufficiently small nonzero displacement in one such ball with

$$
c_\eta^2\theta h_i\le \|v\|^2 < c_\eta^2 h_i.
$$

The support inequality at two opposite displacements [controls the linear term](P21481/SectionRemoveLinear.lean). This yields [the second expansion](P21481/SectionIdentifyLimit.lean) for every supporting slope and every point of the inner half-ball. The [derivative of the gradient](P21481/SectionHessianLimit.lean) exists there and equals the limiting matrix $P$. In particular $\det P=f(x)$. These implications still require [FrozenOscillation](P21481/SectionEllipticityOfOscillation.lean). Pointwise differentiability of the gradient leaves the uniform Hessian bound and the half-Hölder estimate to prove.

## Schauder estimates

The [half-ball bound](P21481/InteriorSchauderHalf.lean) asks for a constant independent of the radius. The [modulus estimate](P21481/NormalizedSchauder.lean) allows dependence on the radius and also controls differences of Hessians. **[Both estimates are proved](P21481/SchauderProof.lean)** in any finite-dimensional real inner product space. The second implies the first and is equivalent to its [unit-ball case](P21481/SchauderUnit.lean).

For a ball of center $x$ and radius $s>0$, put $v(p)=u(x+sp)$. The [chain rule](P21481/SchauderScale.lean) multiplies the gradient by $s$ and the Hessian by $s^2$. The equation is homogeneous, and the normalized distance in the coefficient bound becomes the distance between points in the unit ball. The [scaled estimate](P21481/SchauderScaledEstimate.lean) therefore uses one constant chosen at radius one, before choosing the ball or the solution. It controls both scaled derivatives and the half-Hölder oscillation of the scaled Hessian.

Eleven statements and their four [versions starting from the law](P21481/TangentLinearEstimates.lean) now omit both Schauder inputs. The [replacement estimate](P21481/ReplacementLinearEstimates.lean) drops its sole Schauder input. The suffixes `_linear` and `_linear_from_law` identify these versions.

### Averaging the Hessian

For the unit ball write $H=D^2u$ and $J$ for a bound on $|u|$. The [kernel reduction](P21481/SchauderKernelReduction.lean) reduces both Schauder estimates to [three bounds for a family of nonnegative averaging kernels](P21481/SchauderKernel.lean). Each kernel has mass one and is supported within distance $r$ of its center. Constants must be uniform over the solutions and coefficient fields in the unit estimate.

**Three estimates used in the proof.** Write $A(x,r)$ for the weighted average of $H$ and let $M$ bound the norm of $H$ pointwise on the ball of integration.

1. Bound $r^2 ‖A(x,r)‖$ by a constant times $J$.
2. Bound the norm of the radius derivative of $A(x,r)$ by a constant times $M/\sqrt r$.
3. For centers at distance $d≤r/2$, bound the integral of the absolute difference of the two kernels by a constant times $d/r+\sqrt r$.

**Proved from these bounds.** [Changing the radius to the square of a parameter](P21481/SchauderScaleError.lean) gives an approximation error of order $M\sqrt r$. At a [maximum of the weighted Hessian norm](P21481/SchauderPeak.lean), the norm on a smaller ball is at most four times its value at the center. [Choosing the radius](P21481/SchauderAbsorb.lean) as a small fixed fraction of the remaining distance gives an interior Hessian bound. The [gradient bound](P21481/SchauderGradient.lean) follows by testing the linear approximation in the gradient direction.

For the two-point estimate, [equal masses cancel the constant part](P21481/SchauderWeights.lean). The remaining integral is bounded by the oscillation times the integral of the absolute difference of the kernels. [Maximize the continuous difference](P21481/SchauderPairAbsorb.lean)

$$
‖H(y)-H(x)‖-CM\sqrt{‖y-x‖}
$$

on a closed ball around $x$. At a positive maximum the distance must be small. Choosing the averaging radius to be a sufficiently large multiple of this distance gives a contradiction. This avoids assuming in advance that the Hölder seminorm is finite.

### The frozen metric

Fix a point and write $L$ for its coefficient functional. The [symmetric matrix](P21481/SchauderMatrix.lean) $A$ satisfies $\langle Av,v\rangle=L(v\otimes v)$. This uses only the rank-one tests in the equation. The [inverse](P21481/SchauderMatrixBound.lean) $B$ satisfies $\|Bv\|\leq \|v\|/a$. Expanding $B$ in an orthonormal basis in both orders gives the [trace identity](P21481/SchauderMatrixTrace.lean) $L(B)=d$, even when $L$ has a skew part.

The [metric bounds](P21481/SchauderMetric.lean) explain how to localize the kernel. If $\|L\|\leq K$, then

$$
\|v\|^2 \leq q(v)=\frac{K^2}{a}\langle Bv,v\rangle
\leq \frac{K^2}{a^2}\|v\|^2.
$$

Thus the region $q(v)<1$ lies inside the unit ball and contains the ball of radius $a/K$. Changing the coefficient by $\delta$ in operator norm changes the inverse by at most $\delta/a^2$.

### Normalizing the kernel

Choose a [smooth cutoff](P21481/SchauderProfile.lean) $f$ equal to one on $[0,1/2]$ and zero on $[1,\infty)$. Write $F_x(v)=f(q_x(v))$. The [mass](P21481/SchauderMass.lean) $Z_x$ of $F_x$ is at least the volume of the ball of radius $a/(2K)$, independently of the center. For every $r>0$ define

$$
k_{x,r}(w)=\frac{F_x((w-x)/r)}{r^d Z_x}.
$$

[Translation and dilation](P21481/SchauderDilation.lean) give integral one. The [same family](P21481/SchauderKernelFamily.lean) works at every radius. Each kernel is nonnegative and vanishes outside the closed ball of radius $r$ about $x$. Its product with the Hessian is [integrable](P21481/SchauderDilationLocal.lean) using only continuity on that ball.

### Comparing nearby centers

For $p$ in the half ball, $0<r\leq 1/8$ and $‖z-p‖\leq r/2$, the [two-center estimate](P21481/SchauderKernelPair.lean) gives

$$
\int |k_{z,r}-k_{p,r}|\,d\mu
\leq D\left(\frac{‖z-p‖}{r}+\sqrt r\right).
$$

The constant is chosen before the coefficient field. [Rescale around $p$](P21481/SchauderScaledIntegral.lean). Both profiles vanish outside the ball of radius two. The first term measures the [translation](P21481/SchauderShiftDelta.lean) and the second bounds the [change of the quadratic form](P21481/SchauderQuadDelta.lean) by the coefficient modulus. [Normalization](P21481/SchauderNormalized.lean) costs at most a factor of two divided by the lower mass bound.

### Bounding the average Hessian

For a smooth compactly supported kernel $k$, [two integrations by parts](P21481/SchauderLocalIBP.lean) give the [operator identity](P21481/SchauderHessianTransfer.lean)

$$
\int k D^2u\,d\mu=\int u D^2k\,d\mu.
$$

Only local second derivatives of $u$ on the supporting ball are needed. The [Hessian of the profile](P21481/SchauderFamilyBound.lean) varies continuously with both the inverse matrix and the point. Compactness gives a uniform bound. [Spatial scaling](P21481/SchauderPull.lean) contributes $r^{-2}$, and the volume factor cancels in the [normalized integral](P21481/SchauderWeighted.lean). Thus for $|u|\leq J$ on the ball,

$$
r^2\left\|\int k_{x,r} D^2u\,d\mu\right\|\leq C J.
$$

### Differentiating the kernel

Put $c=K^2/a$ and take the [primitive](P21481/SchauderPotential.lean) of the cutoff from $1$ to $s$. Composing it with the scaled quadratic form gives a compactly supported test function $P$. The [pointwise radius derivative](P21481/SchauderRadiusIdentity.lean) is

$$
\partial_r k_{x,r}=-\frac{r}{2c\,r^d Z_x}L_x(D^2P).
$$

[Exchanging mixed derivatives](P21481/SchauderMixed.lean) twice gives the [operator identity](P21481/SchauderCrossTransfer.lean)

$$
\int L_x(D^2P)D^2u\,d\mu=\int L_x(D^2u)D^2P\,d\mu.
$$

Only $P$ needs third derivatives. The frozen equation error now gives the [bound](P21481/SchauderRadiusBound.lean)

$$
\left\|\int (\partial_r k_{x,r})D^2u\,d\mu\right\|\leq \frac{CM}{2\sqrt r}.
$$

### Passing the derivative through the integral

The Hessian is continuous on a [slightly larger closed ball](P21481/SchauderCompactDiff.lean) because the solution is locally twice continuously differentiable at every point of the original compact ball. For radii near $r$, the kernel and its radius derivative vanish outside this larger ball. [Joint continuity](P21481/SchauderRadiusContinuous.lean) gives a uniform bound on the product of a compact radius interval and this ball. A constant times the indicator of the ball is therefore an integrable majorant. [Differentiation under the integral](P21481/SchauderProof.lean) gives the required estimate on the derivative of the average and completes both Schauder proofs.

## Dirichlet existence

The [original statement](P21481/ZeroBoundaryConvex.lean#L31) prescribes the slope image measure of a convex function defined on a neighborhood of the closed domain. The [source measure](P21481/DirSourceMeasure.lean) is finite on the domain, even if the boundary has flat faces. The [reduction](P21481/DirEulerEquation.lean) keeps the same Haar measure and works on any nonempty bounded open convex domain $S$.

**Proved.** Write $K$ for the closure of $S$ and $v^*$ for the conjugate taken over $K$. Let $v$ be continuous and convex on $K$, with zero boundary values. Suppose that for each continuous $g$ supported in a compact subset of the interior and each $0<t≤1$,

$$
t \int_S g\,d\nu ≤ \int \big((v-tg)^*(y)-v^*(y)\big)\,d\mu(y).
$$

At almost every slope, [the difference quotient](P21481/DirVariation.lean) tends to the value of $g$ at the unique maximizer. [Large slopes](P21481/DirLocalization.lean) are unaffected by the perturbation. This justifies [integration of the limit](P21481/DirIntegralVariation.lean) over the whole space. Testing both signs of $g$ gives [equality on test functions](P21481/DirStationarity.lean). [Local finiteness and compact exhaustion](P21481/DirPushMass.lean) extend it to every measurable subset of $S$. Thus the slope image measure of $v$ equals the prescribed measure there.

**Construction.** Let $H$ be the support function of $K$. On slope space consider nonnegative integrable functions $h$ with Lipschitz constant at most twice a radius bounding $K$ about the origin. For each $h$, [form a convex potential](P21481/DirPrimal.lean) and [minimize](P21481/DirMinimum.lean)

$$
v_h(x)=\sup_y \big(\langle x,y\rangle-H(y)-h(y)\big),
\qquad J(h)=\int h\,d\mu+\int_K v_h\,d\nu.
$$

The potential lies between $-h(0)$ and zero on $K$. At a boundary point choose a supporting normal. Along its ray the first two terms in the supremum cancel. [Integrability and uniform continuity](P21481/DirRaySmall.lean) make $h$ arbitrarily small there. This proves [zero boundary values and continuity](P21481/DirTrace.lean), including on flat faces.

In positive dimension a ball of volume greater than the prescribed mass [bounds the value at zero](P21481/DirCoercivity.lean) along a minimizing sequence. [Compactness](P21481/DirAscoli.lean) gives a subsequence. [Fatou’s lemma](P21481/DirLowerCost.lean) applies separately to the excess and to the potentials shifted by a common lower bound. The limit attains the minimum. For an interior perturbation, the conjugate of the perturbed potential minus $H$ is an [admissible competitor](P21481/DirCompetitor.lean). [Comparing costs](P21481/DirMinimalVariation.lean) gives the required variation inequality. In dimension zero the [final proof](P21481/DirichletProof.lean) uses the given potential directly.

## Scalar variance

The [proof](P21481/ScalarBLProof.lean) covers the [original hypotheses](P21481/ScalarBrascampLieb.lean) in every finite dimension. The Lipschitz test function need not be bounded. The estimate also permits infinite energy. The [vector variance lemma](P21481/VectorBL.lean) and its applications now use this proof.

**Integral comparison.** For three continuous functions on an open convex domain, assume $f(x)+g(y) ≤ 2h((x+y)/2)$. Then [the integral of the exponential of $h$](P21481/PLCompare.lean) dominates the smaller of the two exponential integrals. To see this, [lift the domain](P21481/PLLift.lean) by attaching an auxiliary ball of dimension $n$ and radius $1+f(x)/n$, empty when this radius is nonpositive. Midpoints of the two lifts belong to the third. The [fiber volume formula](P21481/PLVolume.lean) and Brunn–Minkowski give the comparison for powers. [Dominated convergence](P21481/PLPower.lean) gives the exponential limit.

**Second variation.** Center the test function on the ball with respect to the weight $e^{-F}$. [Tilt the exponent in opposite directions](P21481/BLTiltCompare.lean). Both integrals have vanishing linear term and the same quadratic lower bound. At midpoint $x$ take the maximum over displacements $v$ of length at most the ball radius of

$$
t(g(x+v)-g(x-v)) - F(x+v) - F(x-v) + 2F(x).
$$

Divide by $t^2$ to obtain the [midpoint cost](P21481/BLCost.lean). A quadratic lower bound on the second difference of $F$ forces [maximizing displacements](P21481/BLCostBound.lean) to have length at most a constant times $t$. The [variance estimate](P21481/BLVarianceCost.lean) has coefficient one when the cost converges almost everywhere.

**Limiting cost.** [Compactness](P21481/BLHessianMin.lean) gives a uniform lower bound for the Hessian on the double ball in unit directions. At a differentiability point of $g$, the [Taylor remainders](P21481/BLUniformGap.lean) are negligible after division by $t^2$ for displacements of order $t$. [Completing the square](P21481/BLCompleteSquare.lean) gives the upper bound. Taking the displacement to be $t$ times the inverse Hessian applied to the gradient gives the matching [lower bound](P21481/BLCostLimit.lean).

**From balls to the whole space.** On each ball subtract the [weighted mean](P21481/BLBallCenter.lean) of the test function. Integrability gives convergence of those means. [Fatou’s lemma](P21481/BLExhaustBalls.lean) then bounds the global variance with the limiting center.

## Spherical harmonic separation

[Exact statement](P21481/AngularLaplacianPair.lean#L17) · [Polar Laplacian](P21481/PolarLaplacian.lean) · [Integration by parts](P21481/KernelDirectionalDerivative.lean)

For a nonzero continuous function on the unit sphere we need one bounded linear functional. It must detect that function and satisfy the adjoint eigenvalue identity for **every** angular Laplacian pair. The sixth increment proves a [reduction to power tests](P21481/SeparationPowerTests.lean) in eight lemmas.

**Proved.** For any strictly positive continuous linear functional on the sphere, some power of a linear form detects the given nonzero function. The proof [concentrates a shifted power](P21481/PeakPowerPositive.lean) where the function has fixed sign, then [removes the shift](P21481/SpherePowerMoment.lean). If the moments satisfy the angular Laplacian recurrence, the [least nonzero moment](P21481/MomentSeparation.lean) can be corrected to an eigenfunctional. The [recursion](P21481/LowerMomentInverse.lean) only compares degrees of the same parity. It also works in dimension one.

**The seventh increment closes the analytic step.** [Integrate against a radial weight](P21481/AnnularFunctional.lean) supported in an annulus and strictly positive near the unit sphere. Multiply the two radially constant extensions by the same smooth cutoff. [Two integrations by parts](P21481/CompactTraceIBP.lean) and [cancellation of the radial terms](P21481/AnnulusCancel.lean) give the adjoint identity. For degree $j$ the [trace calculation](P21481/PowerTrace.lean) gives the eigenvalue $-j(j+d-2)$ and a lower term with coefficient $j(j-1)$. The [final proof](P21481/SphericalSeparationProof.lean) works for every finite-dimensional real inner product space.

## Transport uniqueness

Suppose two convex potentials $u,v$ vanish at zero and their gradients push the rank law to the same target. [The uniqueness theorem](P21481/RankDataUnique.lean) identifies the potentials and their full subdifferentials everywhere on the open unit ball, their restricted conjugates everywhere, and their gradients almost everywhere on the ball. In particular the set of median slopes at zero is independent of the choice of potential.

1. Write $D=v^*-u^*$ for the difference of the restricted conjugates. The supporting inequalities give $D(∇v) ≤ u-v ≤ D(∇u)$ almost everywhere. Applying [a bounded increasing test](P21481/OrderedPushforwardTest.lean) gives equal integrals even when the target has no moments. Equality in the supporting inequalities yields [equal gradients](P21481/RankGradientUnique.lean).
2. On each smaller closed ball, [compactness of bounded slopes](P21481/CommonSlopeClosure.lean) extends the common slope property from a dense set to every point.
3. [Divide the segment](P21481/CommonSlopeMesh.lean) from zero to $x$ into $n$ equal parts. Supporting inequalities bound $n|u(x)-v(x)|$ by the difference of the endpoint slopes paired with $x$. Letting $n$ grow gives [pointwise equality](P21481/RankPotentialUnique.lean).

## Transport existence

**Finite targets.** For any probability law on a finite index set and any choice of sites, [the construction](P21481/FiniteRankTransport.lean) gives a convex potential on the whole space, normalized at zero. Its gradient sends the rank law to the prescribed distribution of sites. Sites may coincide and some masses may vanish.

1. Take the [maximum of affine functions](P21481/SiteEnvelope.lean) with slopes equal to the sites. Minimize the mean value of this maximum under the rank law minus the mass-weighted mean height.
2. After subtracting the largest height, [raise the lowest planes](P21481/SiteClip.lean) to twice the negative of the maximum site norm. The envelope on the ball stays unchanged and the cost cannot increase. [Continuity](P21481/SiteIntegral.lean) gives [a minimum](P21481/SiteMinimum.lean) on this compact box.
3. [Perturb each height](P21481/SiteTilt.lean) by a test function evaluated at its site. At almost every rank all maximizing planes have the same slope. The difference quotient is bounded by one for tests bounded by one, so [dominated convergence](P21481/SiteDerivative.lean) gives the derivative. [Stationarity](P21481/SiteStationary.lean) for indicators of Borel sets gives [equality of the laws](P21481/SitePushforward.lean).

**Arbitrary targets.** [Finite approximations](P21481/RankApproximation.lean) converge pointwise to the identity and have norm at most twice the input norm. Each approximating law has its own exact normalized potential. The bound need not be integrable.

**Passage to the limit.** Fix a smaller ball. If a slope at a point in it is large, [monotonicity](P21481/RankSlopePatch.lean) forces every slope on a nearby ball of fixed radius to have at least one third its norm. The rank law gives that ball a uniform positive mass. The [target tails](P21481/RankPatchTail.lean) are uniformly small outside a sufficiently large ball. This proves [local bounds on all slopes](P21481/RankUniformSlopes.lean).

Normalization at zero and [local Lipschitz estimates](P21481/RankLocalLipschitz.lean) now give [a convergent subsequence](P21481/RankSubsequence.lean) on the open ball. At almost every rank, [every cluster point of the gradients](P21481/RankGradientLimit.lean) must equal the gradient of the limiting potential. [Bounded continuous tests](P21481/RankLimitLaw.lean) identify the pushforward without a moment bound. The [combined theorem](P21481/RankTransportExistence.lean) includes uniqueness on the open ball.

**Applications.** For absolutely continuous targets, the [two gradient maps](P21481/RankPotentialLaw.lean) are inverse almost everywhere. This file also proves the three region and median laws. The 15 density applications start from a probability law and its density in [median estimates](P21481/MedianFromLaw.lean), [full support](P21481/FullSupportFromLaw.lean), [range and contours](P21481/RangeFromLaw.lean) and [tangent laws](P21481/TangentLinearEstimates.lean). The last four still require the Alexandrov interior estimate. In the small oscillation theorem both constants precede the choice of probability law. The [index checker](scripts/correspondence.py) compares the 15 statements with the earlier versions after substituting the constructed potential. These changes overlap the reductions above.

## Baseline inventory

The table counts distinct signatures among the [71 phase 1 entries](verification/phase1-types.txt). The counts overlap. They measure direct mentions, not transitive dependencies or proof difficulty. The [task file](phase2-obligations.json) records planned work and the first integration targets.

| Input | Signatures |
|---|---:|
| [ContactSum](P21481/ContactRigidity.lean#L16) | 13 |
| [OpenBrunnMinkowski](P21481/OpenBrunnMinkowski.lean#L21) | 17 |
| [ScalarBrascampLieb](P21481/ScalarBrascampLieb.lean#L13) | 19 |
| [AlexandrovExpansion](P21481/AlexandrovExpansion.lean#L15) | 18 |
| [SphericalHarmonicSeparation](P21481/AngularLaplacianPair.lean#L17) | 13 |
| [AlexandrovZeroComparison](P21481/ZeroBoundaryConvex.lean#L23) | 14 |
| [AlexandrovDirichlet](P21481/ZeroBoundaryConvex.lean#L31) | 14 |
| [AlexandrovInteriorHalf](P21481/AlexandrovInteriorHalf.lean#L16) | 12 |
| [InteriorSchauderHalf](P21481/InteriorSchauderHalf.lean#L11) | 12 |
| [InteriorSchauderModulus](P21481/NormalizedSchauder.lean#L11) | 11 |
| [BallAlexandrovStability](P21481/BallAlexandrovStability.lean#L16) | 2 |
| [AlexandrovWeakContinuity](P21481/AlexandrovWeakContinuity.lean#L17) | 3 |
| [EntireAlexandrovMeasure](P21481/ContrastPinched.lean#L13) | 1 |
| [StrictInteriorTwo](P21481/StrictInteriorTwo.lean#L12) | 3 |
| [OffOrigin](P21481/FullSupport.lean#L31) · differentiability away from zero | 1 |
| TransportData · signatures mentioning the rank pushforward | 18 |

TransportData flags a construction or identification question. A pushforward hypothesis can itself be part of a theorem. Check the actual manuscript before replacing it. A dash below means no listed marker was found. It does not by itself certify completeness. For example, the [local theorem](P21481/LongAxes.lean#L71) has a separate proof with no literature input, while auxiliary arguments may have substantial mathematical premises.

## Signature map

| Entry | Markers |
|---|---|
| [local_regularity](verification/phase1-types.txt#L1) | — |
| [liouville](verification/phase1-types.txt#L4) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus |
| [realize_radial](verification/phase1-types.txt#L42) | — |
| [realize_fast_density](verification/phase1-types.txt#L50) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, AlexandrovZeroComparison, AlexandrovDirichlet, BallAlexandrovStability, AlexandrovWeakContinuity |
| [growth_in_dimension_three](verification/phase1-types.txt#L73) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus |
| [median_scale_local_density](verification/phase1-types.txt#L115) | TransportData |
| [median_scale_convex_support](verification/phase1-types.txt#L130) | TransportData |
| [full_support_homeomorphism](verification/phase1-types.txt#L146) | OffOrigin, TransportData |
| [distribution_range](verification/phase1-types.txt#L159) | ContactSum, TransportData |
| [low_dimension_full_range](verification/phase1-types.txt#L191) | ContactSum, TransportData |
| [realize_normal_dimension](verification/phase1-types.txt#L207) | — |
| [unitBall_regions](verification/phase1-types.txt#L224) | — |
| [unitBall_regions_inter](verification/phase1-types.txt#L236) | — |
| [gradient_region_inverse](verification/phase1-types.txt#L240) | TransportData |
| [gradient_region_law](verification/phase1-types.txt#L249) | TransportData |
| [median_null](verification/phase1-types.txt#L264) | TransportData |
| [one_sided_localization](verification/phase1-types.txt#L271) | — |
| [john_mass_and_width](verification/phase1-types.txt#L294) | — |
| [section_blowup](verification/phase1-types.txt#L331) | — |
| [compression](verification/phase1-types.txt#L343) | — |
| [long_axis_count](verification/phase1-types.txt#L353) | — |
| [contact_dimension](verification/phase1-types.txt#L360) | — |
| [affine_views](verification/phase1-types.txt#L371) | — |
| [ProjectedViewLaw.principal](verification/phase1-types.txt#L420) | — |
| [original_functional_limit](verification/phase1-types.txt#L431) | — |
| [limit_functional_bounds](verification/phase1-types.txt#L462) | — |
| [limit_functional_ac](verification/phase1-types.txt#L485) | — |
| [height_dissipation_ae](verification/phase1-types.txt#L502) | — |
| [height_limit](verification/phase1-types.txt#L528) | — |
| [cutoff_lemma](verification/phase1-types.txt#L559) | — |
| [physical_limit](verification/phase1-types.txt#L586) | — |
| [projected_equation](verification/phase1-types.txt#L609) | — |
| [plateau_lemma](verification/phase1-types.txt#L647) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion |
| [vector_variance_lemma](verification/phase1-types.txt#L692) | ScalarBrascampLieb |
| [ball_lemma](verification/phase1-types.txt#L719) | ScalarBrascampLieb, AlexandrovExpansion |
| [propagation_in_height](verification/phase1-types.txt#L740) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion |
| [replacement_supremum](verification/phase1-types.txt#L759) | AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf |
| [modes_global](verification/phase1-types.txt#L800) | SphericalHarmonicSeparation |
| [modes_lemma](verification/phase1-types.txt#L807) | SphericalHarmonicSeparation |
| [preliminary_rigidity](verification/phase1-types.txt#L814) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus |
| [exact_critical_rigidity](verification/phase1-types.txt#L851) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus |
| [cone_reflection](verification/phase1-types.txt#L872) | — |
| [least_dimension](verification/phase1-types.txt#L899) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion |
| [axis_splitting](verification/phase1-types.txt#L938) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion |
| [short_plane](verification/phase1-types.txt#L957) | — |
| [cylinder_of_liouville](verification/phase1-types.txt#L983) | AlexandrovWeakContinuity |
| [realize_fast](verification/phase1-types.txt#L1011) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, AlexandrovZeroComparison, AlexandrovDirichlet, BallAlexandrovStability, AlexandrovWeakContinuity |
| [ray_realization](verification/phase1-types.txt#L1039) | — |
| [rayDomain_frontier](verification/phase1-types.txt#L1058) | — |
| [contact_rigidity](verification/phase1-types.txt#L1060) | ContactSum, TransportData |
| [quantile_contour_properties](verification/phase1-types.txt#L1077) | ContactSum, TransportData |
| [boundary_contours](verification/phase1-types.txt#L1101) | ContactSum, TransportData |
| [inverse_slope_scale](verification/phase1-types.txt#L1128) | — |
| [inverse_rank_scale](verification/phase1-types.txt#L1145) | ContactSum, TransportData |
| [support_flatness](verification/phase1-types.txt#L1164) | ContactSum, TransportData |
| [flat_optimal](verification/phase1-types.txt#L1184) | — |
| [no_stronger_flatness](verification/phase1-types.txt#L1204) | — |
| [quadratic_separation_interior](verification/phase1-types.txt#L1209) | ContactSum, TransportData |
| [median_tangent](verification/phase1-types.txt#L1226) | ContactSum, OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, TransportData |
| [median_tangent_relative](verification/phase1-types.txt#L1278) | ContactSum, OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, TransportData |
| [median_contrast](verification/phase1-types.txt#L1337) | ContactSum, OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, EntireAlexandrovMeasure, TransportData |
| [median_oscillation](verification/phase1-types.txt#L1387) | ContactSum, OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, TransportData |
| [cone_shape](verification/phase1-types.txt#L1431) | — |
| [plane_log_asymptotic](verification/phase1-types.txt#L1461) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, StrictInteriorTwo |
| [plane_green](verification/phase1-types.txt#L1490) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, StrictInteriorTwo |
| [plane_transverse_corollary](verification/phase1-types.txt#L1530) | OpenBrunnMinkowski, ScalarBrascampLieb, AlexandrovExpansion, SphericalHarmonicSeparation, AlexandrovZeroComparison, AlexandrovDirichlet, AlexandrovInteriorHalf, InteriorSchauderHalf, InteriorSchauderModulus, StrictInteriorTwo |
| [normalized_cut_mass](verification/phase1-types.txt#L1574) | — |
| [cut_density_mass](verification/phase1-types.txt#L1581) | — |
| [exposed_cut_growth](verification/phase1-types.txt#L1589) | — |
| [exterior_hessian](verification/phase1-types.txt#L1622) | — |
| [ray_continuation](verification/phase1-types.txt#L1625) | ContactSum |
