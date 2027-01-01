# A singular Monge–Ampère equation and the center-outward median

**Qihang Wang and Weiye Li** · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [arXiv PDF](https://arxiv.org/pdf/2612.45031)

**Lean 4 · Phase 1 in progress** &nbsp; [Proof guide](GUIDE.md) · [39 statements](Claims.md) · [12-step plan](PROOF_PLAN.md) · [Verification](#checking-the-proofs)

## Why is the median a single point?

The center-outward median is the set of supporting slopes of a convex transport potential $u$ at the origin. Even for a distribution with convex support, this set can meet the boundary of the support. What prevents it from containing a whole segment?

The answer is a sharp local estimate. In dimension $d\ge 2$, when the Monge–Ampère measure of $u$ is comparable to $|x|^{1-d}\,dx$ near zero, the slopes over small balls satisfy

$$
c\,r^{1/d} \leq \operatorname{diam}\!\left(\bigcup_{x\in \overline B_r(0)} \partial u(x)\right) \leq C\,r^{1/d}.
$$

The upper bound forces a unique slope at zero. The lower bound shows that the exponent is sharp.

## Follow the argument

| Question | Mathematical conclusion | Lean proof |
|---|---|---|
| Where does $1/d$ come from? | Counting the long axes of sections yields both bounds. | [Local regularity](P21481/LongAxes.lean#L71) |
| How does this apply to transport? | Under the density hypotheses, the transport equation gives the required measure comparison and a unique median $m$. | [Median estimates](P21481/MedianRates.lean#L26) |
| Which ranks are missing? | At a boundary median the missing ranks are precisely the unit ball intersected with the outer normal cone at $m$. | [Range theorem](P21481/DistributionRange.lean#L15) |
| What happens to the contours? | A single homeomorphism sends all boundary-case contours to spheres tangent at the origin. | [Boundary contours](P21481/BoundaryContours.lean#L14) |

[Read the geometric proof](GUIDE.md#a-short-proof-tour) · [Explore the analytic lemmas](GUIDE.md#a-guide-to-the-mathematics) · [See a worked example](RAY.md)

## How far is the Lean formalization?

**33 of 39 numbered statements** are covered in phase 1, including [growth and rigidity](P21481/Liouville.lean). Results from earlier literature enter as [explicit hypotheses](GUIDE.md#what-is-assumed). The six open statements concern planar asymptotics and tangent limits.

| Steps | Status | Scope |
|---|---|---|
| 1–8 | Proved in phase 1 | Local estimates, transport, limiting sections, rigidity and [splitting](Claims.md#splitting-on-one-solution) |
| 9 | Proved in phase 1 | [Liouville dichotomy](Claims.md#growth-and-rigidity-at-positive-density), [cylindrical profiles](Claims.md#the-liouville-branch-and-the-cylinder) and realization of every rank |
| 10 | In progress | [Planar Green identity and logarithmic asymptotics](Claims.md#the-partial-legendre-transform) |
| 11 | Open | Tangents, contrast and oscillation |
| 12 | Pending | Compare every statement with the paper and rebuild from pinned sources |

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

## How does the planar argument begin?

Fix the height $y$ and replace $x$ by the slope $p=U_x(x,y)$. The key point is that this change of variables works even on the singular axis. The determinant equation then becomes an equation for a single second derivative away from that axis.

[Construct the inverse](P21481/PlaneCoordinatesExist.lean) → [Differentiate the transform](Claims.md#the-partial-legendre-transform) → [Integrate on strips](Claims.md#the-green-identity-on-a-strip)

[Local integrability](Claims.md#local-integrability-of-the-fluxes) follows from classical regularity away from the axis. The [paired integrand is absolutely integrable down to zero height](Claims.md#approaching-the-singular-axis) on bounded horizontal intervals. The [tail estimate](Claims.md#absolute-convergence-on-the-half-plane) gives absolute convergence on the entire half-plane. The [passage from the original equation](Claims.md#from-the-entire-solution-to-the-green-identity) now includes strict convexity and the choice of axes. The [transverse slope estimate](Claims.md#growth-perpendicular-to-the-limiting-line) follows from a quantitative bound on the rotation of the axes. The classical equation off the origin remains to be connected.

## Checking the proofs

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lakefile.toml). With Lean installed, run the following in the repository root.

```sh
lake exe cache get
lake build
```

[Root imports](P21481.lean) · [Axiom report](verification/transverse-growth-axioms.txt) · [Source checksums](verification/transverse-growth.sha256) · [Verification history](ROADMAP.md)

The reports record dependencies of checked Lean declarations. The [statement inventory](Claims.md) tracks correspondence with the paper separately.

[Development history](HISTORY.md) · [Proof guide](GUIDE.md#a-guide-to-the-mathematics)
