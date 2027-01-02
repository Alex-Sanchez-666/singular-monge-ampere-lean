# A singular Monge–Ampère equation and the center-outward median

**Qihang Wang and Weiye Li** · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [arXiv PDF](https://arxiv.org/pdf/2612.45031)
[Phase 2 plan and dependency map](PHASE2.md) · [Phase 1 proof guide](GUIDE.md)


**Phase 1 complete under [explicit literature assumptions](GUIDE.md#what-is-assumed).** The Lean 4 formalization covers the paper’s 39 theorems, propositions, lemmas and corollaries, the [thin-cylinder example](REVIEW.md#why-does-doubling-fail) and the [continuation remark](REVIEW.md#continuation-of-the-potential).

[Browse all 39 results](CORRESPONDENCE.md) · [Read the proof guide](GUIDE.md) · [Compare the statements](REVIEW.md) · [Check the proofs](#verification)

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
| [Local regularity](REVIEW.md#the-four-theorems-in-the-introduction) | Counting the long axes of sections gives the sharp diameter estimate. | [Statement](P21481/Reduction.lean#L20) · [Proof](P21481/LongAxes.lean#L71) |
| [Growth and rigidity](ANALYSIS.md#which-growth-rates-are-possible) | Entire solutions obey a radial estimate or grow faster along a limiting plane. The profile convergence statement concerns the exact equation. | [Alternatives](P21481/NormalizedAlternatives.lean#L12) · [Proof](P21481/Liouville.lean#L17) |
| [The median and its scale](CORRESPONDENCE.md#main-theorems) | Local density control transfers the estimate to transport. The median is unique and central regions have diameter of order $r^{1/d}$. | [Statement](P21481/MedianScale.lean#L9) · [Proof](P21481/MedianRates.lean#L12) |
| [Range of the distribution function](GUIDE.md#a-short-proof-tour) | At a boundary median, the missing ranks are the intersection of the open unit ball and the outer normal cone. | [Topology](P21481/RangeTopology.lean#L14) · [Proof](P21481/DistributionRange.lean#L15) |

## Further reading

- **A boundary median in dimension four and above.** [Work through the ray example](RAY.md), then see [why changing the potential outside the ball changes the measure](REVIEW.md#continuation-of-the-potential).
- **Entire solutions.** Follow the [projected equation](CORRESPONDENCE.md#limits-and-projection), the [splitting of the axes](CORRESPONDENCE.md#rigidity-and-growth) and the [logarithm in dimension two](ANALYSIS.md#why-is-the-planar-case-special).
- **Density at the median.** Compare the [tangent theorem](ANALYSIS.md#what-does-the-quantile-limit-say-about-density) with the [oscillation criteria](ANALYSIS.md#what-if-the-density-keeps-oscillating).

## Verification

| Check | Result |
|---|---|
| [Build](verification/STEP12.md) | 2,136 modules plus the root import |
| [Axiom dependencies](verification/phase1-axioms.txt) | 2,835 theorem and lemma reports, each using only `propext`, `Classical.choice` and `Quot.sound` |
| [Lean signatures](verification/phase1-types.txt) | 66 entries for the 39 results and 5 for the continuation remark |

Literature inputs appear as hypotheses in theorem statements. The axiom report checks proof dependencies. The [scope of the independent checks](verification/STEP12.md#independent-checks) explains how we compared those statements with the manuscript.

With [Lean 4.34.1](lean-toolchain) and Python 3 installed, run from the repository root

```sh
lake exe cache get
python3 scripts/audit.py
```

[Reproduction instructions](verification/STEP12.md#reproduction) · [Checksums](verification/phase1.sha256) · [Proof notes](Claims.md) · [12-step plan](PROOF_PLAN.md) · [History](ROADMAP.md)
