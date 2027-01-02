# A singular Monge–Ampère equation and the center-outward median

**Qihang Wang and Weiye Li** · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [arXiv PDF](https://arxiv.org/pdf/2612.45031)

[Results by paper number](CORRESPONDENCE.md) · [Proof guide](GUIDE.md) · [Remaining assumptions](PHASE2.md) · [Verification](#verification)

**Phase 2 is in progress.** Both [linear Schauder estimates](PHASE2.md#schauder-estimates) are proved and applied. Two nonlinear regularity inputs remain open, the [Alexandrov interior estimate](P21481/AlexandrovInteriorHalf.lean) and [interior C² regularity for strictly convex solutions](P21481/StrictInteriorTwo.lean). A [local section construction](PHASE2.md#nonlinear-interior-regularity) gives a common sufficient estimate for both. The [work plan](PHASE2.md#work-order) also tracks the final manuscript review and independent replay.

The [normalized transport potential](P21481/RankTransportExistence.lean) exists and is unique for every target probability law, without moment assumptions. The [paper index](CORRESPONDENCE.md) links all 18 applications to proofs starting from the law. Other completed inputs include [Dirichlet existence](PHASE2.md#dirichlet-existence) and the [scalar Brascamp–Lieb inequality](PHASE2.md#scalar-variance).

[What has been proved](PHASE2.md#what-has-changed) · [Second differentiability](P21481/ExpansionProof.lean) · [Weak continuity](P21481/EntireWeakLimit.lean) · [Stability on balls](P21481/BallStabilityProof.lean) · [Comparison](P21481/ZeroComparisonProof.lean#L81) · [Slope decomposition](P21481/ContactSumProof.lean#L73)

The [phase 1 snapshot](https://github.com/Alex-Sanchez-666/singular-monge-ampere-lean/tree/79338906d356f9d7daca672b9a42eac2ddced0f4) covers all 39 numbered theorems, propositions, lemmas and corollaries under [explicit hypotheses](GUIDE.md#what-is-assumed), along with the [thin-cylinder example](REVIEW.md#why-does-doubling-fail) and [Remark 7.3](P21481/RayClosed.lean#L10).

## Why is the median a single point?

The center-outward median consists of the supporting slopes of a convex transport potential at the origin. Even for a distribution with convex support, the median can meet the boundary of that support. What prevents it from containing a whole segment?

The key is the rate at which the set of slopes shrinks. In dimension $d\ge 2$, suppose the Monge–Ampère measure of $u$ is comparable to $|x|^{1-d} dx$ near the origin. For all sufficiently small $r>0$,

```math
c\,r^{1/d} \leq \mathrm{diam}\!\left(\bigcup_{x\in \overline B_r(0)} \partial u(x)\right) \leq C\,r^{1/d}.
```

Every slope at zero belongs to every one of these sets. The upper bound forces all such slopes to coincide. The lower bound shows the exponent is sharp.

## Four main theorems

| Result | What to look for | Lean |
|---|---|---|
| [1.1 · Local regularity](REVIEW.md#the-four-theorems-in-the-introduction) | Counting the long axes of sections gives the sharp diameter estimate. | [Statement](P21481/Reduction.lean#L20) · [Proof](P21481/LongAxes.lean#L71) |
| [1.2 · Growth and rigidity](ANALYSIS.md#which-growth-rates-are-possible) | Entire solutions obey a radial estimate or grow faster along a limiting plane. The profile convergence statement concerns the exact equation. | [Alternatives](P21481/NormalizedAlternatives.lean#L12) · [Reduced hypotheses](P21481/GrowthLinearEstimates.lean) |
| [1.3 · The median and its scale](CORRESPONDENCE.md#main-theorems) | Local density control transfers the estimate to transport. The median is unique and central regions have diameter of order $r^{1/d}$. | [Statement](P21481/MedianScale.lean#L9) · [Scale](P21481/MedianFromLaw.lean#L11) · [Full support](P21481/FullSupportFromLaw.lean#L11) |
| [1.4 · Range of the distribution function](GUIDE.md#a-short-proof-tour) | At a boundary median, the missing ranks are the intersection of the open unit ball and the outer normal cone. | [Topology](P21481/RangeTopology.lean#L14) · [From the law](P21481/RangeFromLaw.lean#L13) |

### How to read Theorem 1.4

Start with the [probability law and density](P21481/RangeFromLaw.lean#L13). The [transport construction](PHASE2.md#transport-existence) gives the normalized potential. The [separation proof](P21481/ContactSumProof.lean) splits a supporting slope at a boundary point. Together these supply the inputs of the [range argument](P21481/DistributionRange.lean#L15).

### Two scales at infinity

[Corollary 6.5](P21481/CylinderIntrinsic.lean) starts with a solution, its growth estimates, limiting plane and slope image. The [proof](P21481/CylinderOfLiouville.lean) passes to a cylindrical limit. Weak continuity is now proved internally. The [existence of fast growing solutions](P21481/FastDirichlet.lean) now follows without any of the listed literature assumptions.

## Further reading

- **A boundary median in dimension four and above.** [Work through the ray example](RAY.md), then see [why changing the potential outside the ball changes the measure](REVIEW.md#continuation-of-the-potential).
- **Entire solutions.** Follow the [projected equation](CORRESPONDENCE.md#limits-and-projection), the [splitting of the axes](CORRESPONDENCE.md#rigidity-and-growth) and the [logarithm in dimension two](ANALYSIS.md#why-is-the-planar-case-special).
- **Density at the median.** Compare the [tangent theorem](ANALYSIS.md#what-does-the-quantile-limit-say-about-density) with the [oscillation criteria](ANALYSIS.md#what-if-the-density-keeps-oscillating).

## Verification

| Snapshot | Scope | Axiom reports | Lean signatures |
|---|---|---|---|
| [Phase 1](verification/STEP12.md) | Independent build of 2,136 modules and root | [2,835](verification/phase1-axioms.txt) | [71 paper entries](verification/phase1-types.txt) |
| [Phase 2, twenty-three increments](PHASE2.md) | 229 new modules and root against verified phase 1 objects | [3,338](verification/phase2-axioms.txt) | [71 unchanged and 503 new signatures](verification/phase2-types.txt) |

All reported proofs use only standard Lean axioms. Literature assumptions appear as parameters. The [statement review](REVIEW.md) explains how the mathematical scope was checked. A clean rebuild of the entire second phase is pending.

With [Lean 4.34.1](lean-toolchain) and Python 3 installed, run from the repository root

```sh
lake exe cache get
python3 scripts/audit.py
python3 scripts/check_reductions.py
```

[Phase 1 reproduction](verification/STEP12.md#reproduction) · [Current checksums](verification/phase2.sha256) · [Proof notes](Claims.md) · [12-step plan](PROOF_PLAN.md) · [History](ROADMAP.md)
