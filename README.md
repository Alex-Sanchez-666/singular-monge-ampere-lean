# A singular Monge–Ampère equation and the center-outward median

**Qihang Wang and Weiye Li** · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [arXiv PDF](https://arxiv.org/pdf/2612.45031)

[Main results](#follow-the-argument) · [Proof guide](GUIDE.md) · [39 results](CORRESPONDENCE.md) · [Assumptions](GUIDE.md#what-is-assumed) · [Verification](#checking-the-proofs)

**Phase 1 complete.** Lean checks the paper’s new arguments with [earlier results stated as hypotheses](GUIDE.md#what-is-assumed). The [statement index](CORRESPONDENCE.md) links all 39 theorems, propositions, lemmas and corollaries to their proofs. The [mathematical review](REVIEW.md) also covers the [thin-cylinder example](REVIEW.md#why-does-doubling-fail) and the [continuation remark](REVIEW.md#continuation-of-the-potential).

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

## Beyond uniqueness

The paper also studies entire solutions and asks what the quantile map reveals about the density near the median.

| Question | Where to start | Lean proof |
|---|---|---|
| Which growth exponents occur? | [The radial case and faster growth on a limiting plane](ANALYSIS.md#which-growth-rates-are-possible) | [Liouville theorem](P21481/Liouville.lean) |
| Why does a logarithm appear in dimension two? | [From the Green identity to the transverse scale](ANALYSIS.md#why-is-the-planar-case-special) | [Planar asymptotics](P21481/PlaneLogAsymptotic.lean) |
| When is the rescaled quantile map radial? | [Equivalent limits for the density and the map](ANALYSIS.md#what-does-the-quantile-limit-say-about-density) | [Tangent theorem](P21481/MedianTangent.lean) |
| How much can the density vary? | [Small contrast and vanishing lower mean oscillation](ANALYSIS.md#what-if-the-density-keeps-oscillating) | [Contrast](P21481/MedianContrast.lean) · [Oscillation](P21481/MedianOscillation.lean) |

## Checking the proofs

[Verification report](verification/STEP12.md) · [12-step plan](PROOF_PLAN.md) · [Proof notes](Claims.md)

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lakefile.toml). With Lean installed, run the following in the repository root.

```sh
lake exe cache get
lake build
```

[Root imports](P21481.lean) · [Axiom report](verification/phase1-axioms.txt) · [Source checksums](verification/phase1.sha256) · [Verification history](ROADMAP.md)

The reports record dependencies of checked Lean declarations. The [statement inventory](Claims.md) tracks correspondence with the paper separately.

[Development history](HISTORY.md) · [Proof guide](GUIDE.md#a-guide-to-the-mathematics)
