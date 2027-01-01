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

**32 of 39 numbered statements** are covered in phase 1. This includes the [two-scale corollary](Claims.md#the-liouville-branch-and-the-cylinder) as an implication from the Liouville branch. The full Liouville theorem remains open. Results from earlier literature enter as [explicit hypotheses](GUIDE.md#what-is-assumed).

| Steps | Status | Scope |
|---|---|---|
| 1–8 | Proved in phase 1 | Local estimates, transport, limiting sections, rigidity and [splitting](Claims.md#splitting-on-one-solution) |
| 9 | In progress | [Growth after splitting](Claims.md#the-growth-branch-in-all-ranks) and the [normalized dichotomy](Claims.md#choosing-between-the-two-alternatives) |
| 10–11 | Open | Planar logarithmic asymptotics, tangents, contrast and oscillation |
| 12 | Pending | Compare every statement with the paper and rebuild from pinned sources |

**Can one prescribe the fast directions?** Yes. For each $k$ with $1\le k<d$ and each $k$-plane $V$, [the realization proposition](P21481/RealizeFast.lean) constructs an entire solution of the exact equation with $D=1$. Write $M_U(R)$ for the maximum on the sphere of radius $R$. Then locally uniformly in $x$,

$$
\frac{U(Rx)}{M_U(R)}\longrightarrow |P_V x|^{1+1/k}.
$$

For $k=1$ this gives a quadratic profile in the chosen direction. For $k\ge2$ the [global estimate](P21481/RealizeFastHigher.lean) also gives $1+U(x,z)\asymp 1+|x|^{1+1/k}+|z|$ on the two blocks. [Why the spherical normalization works](Claims.md#spherical-normalization)

## Checking the proofs

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lakefile.toml). With Lean installed, run the following in the repository root.

```sh
lake exe cache get
lake build
```

[Root imports](P21481.lean) · [Axiom report](verification/split-growth-axioms.txt) · [Source checksums](verification/split-growth.sha256) · [Verification history](ROADMAP.md)

The reports record dependencies of checked Lean declarations. The [statement inventory](Claims.md) tracks correspondence with the paper separately.

[Development history](HISTORY.md) · [Proof guide](GUIDE.md#a-guide-to-the-mathematics)
