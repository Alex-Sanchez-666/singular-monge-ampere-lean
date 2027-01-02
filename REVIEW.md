# Comparing the paper with the Lean statements

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Statement links](CORRESPONDENCE.md) · [Literature inputs](GUIDE.md#what-is-assumed)

This review is in progress. It records where to inspect quantifiers that are easy to miss in the main theorem files. The [index check](scripts/correspondence.py) verifies source identity and locations. The comparisons below involve mathematical judgment.

## The four theorems in the introduction

**Local regularity.** In [LocalRegularity](P21481/Reduction.lean#L20) the open convex domain, function and measure comparison precede the constants. The estimate applies to every supporting slope and also covers the origin. The derivative is the functional given by the inner product with the slope. The two diameter bounds hold eventually as the positive radius tends to zero.

**Growth and rigidity.** The [threshold and constant](P21481/Liouville.lean#L17) are chosen for a fixed ambient Euclidean space and measure before the density, error and solution. For the paper take Euclidean volume. The [potential](P21481/EntirePotential.lean#L9) carries its Alexandrov measure and the image-volume identity. It requires neither strict convexity nor a bound at infinity.

- The [radial estimate](P21481/NormalizedAlternatives.lean#L31) bounds the sum of both errors for every nonzero point and every slope. Its coefficient is proportional to $D^{1/d}\epsilon$.
- The [fast alternative](P21481/NormalizedAlternatives.lean#L12) asserts convergence of the orthogonal projections with a unique limiting plane for all section frames. Only $k\ge 2$ gives the two-sided power bound and a compact transverse body. The profile limit requires zero error and includes $k=1$.
- Classification and existence have separate proofs. [Full rank](P21481/ExactDensity.lean) uses the radial solution. [Proper ranks](P21481/RealizeFastDensity.lean) allow a prescribed plane of any positive dimension below $d$.

**Median and scale.** [MedianScale](P21481/MedianScale.lean#L9) combines the singleton and the two-sided diameter bounds. The [local density version](P21481/MedianRates.lean#L12) asks for bounds on an open neighbourhood of the entire median set. The [convex support version](P21481/MedianRates.lean#L26) allows the bounds to vary with the radius. Both start from a convex potential with the McCann pushforward identity. The [full-support extension](P21481/FullSupport.lean#L31) uses differentiability away from zero and identifies both directions of the homeomorphism.

**Range.** [RangeTopology](P21481/RangeTopology.lean#L14) distinguishes the fiber of the median from the ranks missing in the boundary case. The [range theorem](P21481/DistributionRange.lean#L15) uses the subgradient sum rule and includes existence for every $j$ satisfying $2j<d-1$, including zero. [Dimensions two and three](P21481/RangeDimension.lean#L35) yield an interior median and full range.

## Which normal cones occur?

In the [ray example](RAY.md), $a=d-3>0$ covers every $d\ge4$. For the [prescribed cone](P21481/PrescribedCone.lean), $j=1+\dim V\ge2$. In dimension one the section in $V$ is an interval. In higher dimensions the [curvature condition](P21481/SectionGeometry.lean#L11) uses a smooth local defining function with positive second derivative in every nonzero tangent direction. The [polar](P21481/SectionCone.lean#L17) has coordinates $te+\xi$ with $t+\langle\xi,w\rangle\le0$ for every $w\in W$. In both constructions [RealizedTransport](P21481/InverseConstruction.lean#L18) includes the probability law, the singleton median at zero and the inverse map on the support.
