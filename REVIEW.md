# Comparing the paper with the Lean statements

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Statement links](CORRESPONDENCE.md) · [Literature inputs](GUIDE.md#what-is-assumed)

This review records where to inspect quantifiers that are easy to miss in the main theorem files. The [index check](scripts/correspondence.py) verifies source identity and locations. The comparisons below involve mathematical judgment.

## The four theorems in the introduction

**Local regularity.** In [LocalRegularity](P21481/Reduction.lean#L20) the open convex domain, function and measure comparison precede the constants. The estimate applies to every supporting slope and also covers the origin. The derivative is the functional given by the inner product with the slope. The two diameter bounds hold eventually as the positive radius tends to zero.

**Growth and rigidity.** The [threshold and constant](P21481/Liouville.lean#L17) are chosen for a fixed ambient Euclidean space and measure before the density, error and solution. For the paper take Euclidean volume. The [potential](P21481/EntirePotential.lean#L9) carries its Alexandrov measure and the image-volume identity. It requires neither strict convexity nor a bound at infinity.

- The [radial estimate](P21481/NormalizedAlternatives.lean#L31) bounds the sum of both errors for every nonzero point and every slope. Its coefficient is proportional to $D^{1/d}\epsilon$.
- The [fast alternative](P21481/NormalizedAlternatives.lean#L12) asserts convergence of the orthogonal projections with a unique limiting plane for all section frames. Only $k\ge 2$ gives the two-sided power bound and a compact transverse body. The profile limit requires zero error and includes $k=1$.
- Classification and existence have separate proofs. [Full rank](P21481/ExactDensity.lean) uses the radial solution. [Proper ranks](P21481/RealizeFastDensity.lean) allow a prescribed plane of any positive dimension below $d$.

**Median and scale.** [MedianScale](P21481/MedianScale.lean#L9) combines the singleton and the two-sided diameter bounds. The [local density version](P21481/MedianRates.lean#L12) asks for bounds on an open neighbourhood of the entire median set. The [convex support version](P21481/MedianRates.lean#L26) allows the bounds to vary with the radius. Both start from a convex potential with the McCann pushforward identity. The [full-support extension](P21481/FullSupport.lean#L31) uses differentiability away from zero and identifies both directions of the homeomorphism.

**Range.** [RangeTopology](P21481/RangeTopology.lean#L14) distinguishes the fiber of the median from the ranks missing in the boundary case. The [range theorem](P21481/DistributionRange.lean#L15) uses the subgradient sum rule and includes existence for every $j$ satisfying $2j<d-1$, including zero. [Dimensions two and three](P21481/RangeDimension.lean#L35) yield an interior median and full range.

**Example in dimension three.** For the exact equation the [three-dimensional corollary](P21481/GrowthThree.lean) specializes the general result at arbitrary positive density. Growth exponent $4/3$ gives the radial solution, $3/2$ gives a planar profile with a compact convex transverse interval, and $2$ gives the normalized quadratic profile on a line.

## Which normal cones occur?

In the [ray example](RAY.md), $a=d-3>0$ covers every $d\ge4$. For the [prescribed cone](P21481/PrescribedCone.lean), $j=1+\dim V\ge2$. In dimension one the section in $V$ is an interval. In higher dimensions the [curvature condition](P21481/SectionGeometry.lean#L11) uses a smooth local defining function with positive second derivative in every nonzero tangent direction. The [polar](P21481/SectionCone.lean#L17) has coordinates $te+\xi$ with $t+\langle\xi,w\rangle\le0$ for every $w\in W$. In both constructions [RealizedTransport](P21481/InverseConstruction.lean#L18) includes the probability law, the singleton median at zero and the inverse map on the support.

## Why the two axis counts contradict each other

[One-sided localization](P21481/OneSided.lean) represents an extended-valued function by its finite values on its effective domain. Only open test sets are needed for the measure bounds. The point need only lie in the closure of the region with a lower bound. The upper bound is local at that point.

The [mass estimate](P21481/JohnMass.lean) retains fixed ball volumes and uses $B=L^*/l$ in the angular integral. The [sequence construction](P21481/SectionBlowup.lean#L13) selects one radius and one sequence of heights if the section estimate fails. Both [compression](P21481/Compression.lean) and the [long-axis bound](P21481/LongAxes.lean#L63) use the same data $q$ and therefore the same $k$. Together they give $d+3\le 2k\le d+1$. No second choice of axes is needed.

The [contact dimension](P21481/ContactDimension.lean) uses the span of the zero set. Its dimension agrees with the affine dimension since the normalized function vanishes at the origin. The [measure comparison](P21481/Comparison.lean#L11) is needed only on a ball about zero.

## What survives the change of coordinates?

[Affine views](P21481/Views.lean#L16) permit arbitrary positive heights. A single strictly increasing subsequence gives convergence of the operators, the normalizing factors, the bodies locally uniformly at positive heights, and the measures against compactly supported tests. The [angular support condition](P21481/AngularRepresentation.lean#L10) tests every open set meeting the unit sphere in the limiting image. The [principal image formula](P21481/PrincipalViewLaw.lean#L11) separates the two poles in rank one from the radial measure in higher rank.

For the height limit, reindex by that subsequence and take the bodies at positive heights. Here is how the clauses fit together.

| Clause | What Lean checks |
|---|---|
| [Cutoff](P21481/CutoffLemma.lean) | Every nonnegative measurable test, including extended-valued tests, the mass identity and a finite second-moment bound |
| [Original coordinates](P21481/OriginalFunctionalLimit.lean#L11) | The denominator is $V_i/t_i^\gamma$ at each fixed $v>0$ |
| [Comparison](P21481/LimitFunctionalBounds.lean#L10) | Both bounds keep the factor $v^{-\gamma}\lvert B(v)\rvert$ |
| [Absolute continuity](P21481/LimitFunctionalAC.lean#L16) | Every compact interval with positive left endpoint |
| [Derivative](P21481/HeightDissipationAE.lean#L14) | The dissipation formula holds for almost every positive height |
| [Monotonicity and rigidity](P21481/HeightLimit.lean#L13) | On each constant interval the scaled projections at its endpoints agree |

The exponent conditions $\gamma=1-\beta$ and $(1+2d)\beta=1+\gamma$ give $\beta=1/(d+1)$ and $\gamma=d/(d+1)$. The comparison concerns the limit of the normalized functionals. It makes no monotonicity claim for each member of the sequence.

## Transport, contours and the inverse scale

[Compactness and Hausdorff convergence](P21481/ConvexRegions.lean) use convexity alone. [The inverse identity](P21481/GradientRegions.lean) adds the pushforward and absolute continuity and ranges over all Borel subsets of the open ball. Conditioning uses the **closed** rank ball of radius $0<a<1$. The [two density hypotheses](P21481/MedianRates.lean) each give the local measure comparison.

[Contact rigidity](P21481/ContactRigidity.lean) requires both a contact inside the rank ball and a nontrivial contact set. It identifies that whole set with the outer normal cone. For [boundary contours](P21481/BoundaryContours.lean) the vector and the homeomorphism are chosen before the radius. Thus every sphere in the image has the same point of tangency. The [interior case](P21481/ContourProperties.lean) uses the inverse transport itself.

In dimensions two and three the [slope bounds](P21481/InverseSlopeScale.lean) are uniform over all slopes at each nearby point. [Inverting the map](P21481/InverseRankScale.lean) changes the exponent from $1/d$ to $d$.

For [flatness](P21481/SupportFlatness.lean) a single constant works at **every sufficiently small radius**. The point may depend on the radius. For each admissible $j\ge1$ the [sharp example](P21481/FlatOptimal.lean) gives the reverse inequality at every point of the support with exponent $2(d-j)/(d-2j)$. This [excludes every larger exponent](P21481/FlatStrict.lean). In the [quadratic separation criterion](P21481/QuadraticSeparation.lean), the unit normal, constant and neighbourhood can all depend on the boundary point.

## From the projected law to a gap at all heights

[Physical normalization](P21481/PhysicalLimit.lean#L12) divides by the diameter at the base height. The limiting diameter is one. The [projected equation](P21481/ProjectedEquation.lean#L18) works for every positive scalar multiplying the limiting operator, so it applies to this normalization. The epigraph closure gives the projected sublevel sets. The weighted identity holds on all Borel sets, and the conjugate is finite with singleton subgradient at zero. Only the lower-rank power concavity uses the Brunn–Minkowski hypothesis. The full-rank weight is constant.

[Vector variance](P21481/VectorVarianceLemma.lean) assumes scalar Brascamp–Lieb and records the positive definite second expansion almost everywhere. Extending the weight by zero outside the open set lets Lean use a measure on the whole space. The [ball lemma](P21481/BallLemma.lean) allows zero on the boundary of the body. Its conclusion includes both equality of the dimensions and a centered ball of positive radius.

The [plateau criterion](P21481/PlateauLemma.lean) tests $2^n$ for every **integer** $n$. The conclusions are locally uniform convergence of the bodies on positive heights, convergence of the functional at the base height, and locally uniform convergence of the rescaled potentials in space. For [propagation](P21481/PropagationInHeight.lean), the constants are chosen after $0<\delta<1/2$ and before the potential, error and height. A low value gives decay at $At$. A high value gives growth at $t/A$.

## Stability and splitting

The [replacement estimate](P21481/ReplacementSupremum.lean) records boundedness of the error set explicitly because the real supremum in Lean is defined even on unbounded sets. The smallness condition controls its supremum divided by $r^2$ plus the density error. The derivative norms carry the factors $1,r,r^2$. Uniform ellipticity and the one-half Hölder bound use the Hessian after rescaling to unit coordinates.

The [mode argument](P21481/ModesLemma.lean) treats the classical polar equation on the punctured space with spherical harmonic separation as an input. The [global statement](P21481/ModesGlobal.lean) uses the growth bound at zero to fix the missing value. The [preliminary alternative](P21481/PreliminaryRigidity.lean#L13) chooses the loss exponent before the density and solution. [Exact critical rigidity](P21481/PreliminaryRigidity.lean#L51) needs a growth bound only for sufficiently large radii.

[Cone reflection](P21481/ConeReflection.lean) uses positive dilations of the closure and a positive concavity exponent from the projected law. It concludes that the open set fills the space. The [least-dimension lemma](P21481/LeastDimension.lean) applies to every minimizing member of the late family. The radius is $\tfrac12 v^{1/(k+1)}$ and the volume ratio is $v^{k/(k+1)}$.

The [splitting threshold](P21481/AxisSplitting.lean) is chosen for a fixed positive loss exponent. Taking the dimensional exponent supplied by preliminary rigidity makes that threshold dimensional. [Splitting](P21481/IterateSplitting.lean) uses zero-based indices. All axes with index below $k$ have the diameter lower bound. Index $k$ is the first short axis. The conclusion includes the projected ball and convergence in norm of orthogonal projections.

## The transverse plane and exact profiles

[Short-plane estimates](P21481/ShortPlane.lean) distinguish the central section from the projection. The central section has doubling ratio tending to one for every positive rank. Uniform boundedness of the transverse projection requires $k\ge2$.

The [two-scale limit](P21481/CylinderOfLiouville.lean) takes the plane, sphere growth, normalized profile and closed slope image supplied by the exact fast branch. The [rescaled arguments](P21481/CylinderPotential.lean) are the two orthogonal components of one vector. The [coefficient](P21481/CylinderLimitUnique.lean) retains the angular moment, volume of the unit ball of the plane and transverse volume. The [realization theorem](P21481/RealizeFast.lean) allows any prescribed proper plane, including a line. Only ranks at least two give the global comparison with $1+\lVert x\rVert^{1+1/k}+\lVert z\rVert$.

## The plane and the moving density

The [Green identity](P21481/PlaneChartGreen.lean) includes integrability of the source and the zero integral with the difference of kernels at $P$ and $1$. The [theorem](P21481/PlaneGreen.lean) supplies an aligned frame and works in both orientations for every $P>1$. The interior regularity input is [StrictInteriorTwo](P21481/StrictInteriorTwo.lean).

[Nonradiality](P21481/PlaneLogAsymptotic.lean) means two points of equal norm have different values. The [transverse corollary](P21481/PlaneTransverseCorollary.lean) uses the same unit direction and positive coefficient $c$ for the locally uniform limit and the diameter constant $4\sqrt{2c}$. It gives two-sided bounds of order $(\log t)^2$ for the slice length and unboundedness of the transverse projection of the dual domain.

[Weak-star convergence](P21481/MedianRelativeTests.lean) tests every compactly supported integrable function. The density uses its zero extension off the support. [The tangent theorem](P21481/MedianTangent.lean) permits any positive sequence tending to zero. The profile takes value zero at zero, and the relative Lebesgue value gives the full one-sided limit. Convergence of the conditional laws is tested against bounded continuous functions.

For [small contrast](P21481/MedianContrast.lean), both constants precede the potential, density, support, neighbourhood, reference value and allowed error. The bound includes zero contrast. In [vanishing lower mean oscillation](P21481/MedianOscillation.lean), the infimum over all real constants is inside the lower limit over radii. No common approximating constant is assumed.

## Additional arguments

### Why does doubling fail?

For $0<s<1/8$, put $A_s=(0,1/2)\times sB^{d-1}$. Its [half-sized copy](P21481/ThinHalf.lean) about $(1/4,0)$ is $(1/8,3/8)\times (s/2)B^{d-1}$. The [coordinate formula](P21481/ThinCoords.lean) separates the axial variable from the cross-section. Both [mass estimates](P21481/ThinBounds.lean) use the same transverse ball volume and the same positive normalization constant.

The smaller cylinder stays away from the singularity. On the original cylinder, restricting to $s<t<1/2$ gives the extra factor

```math
\int_s^{1/2} t^{1-d}\,dt =
\begin{cases}
\log(1/(2s)), & d=2,\\
(s^{2-d}-2^{d-2})/(d-2), & d>2.
\end{cases}
```

The [integral computation](P21481/ThinAxial.lean) gives at least logarithmic divergence in every dimension. [Cancelling the transverse volume](P21481/ThinRatio.lean) proves the [example in orthogonal coordinates](P21481/ThinExample.lean). For each fixed $M\ge0$, the original mass eventually exceeds $M$ times the mass of the half-sized copy.

### Continuation of the potential

Why does a small upper bound on the mass of a section fail to control its normalized mass? Write $A(x)=Lx+b$ and $J=|\det L|$. For $\tilde w=J^{2/d} w\circ A^{-1}$ the [change of variables](P21481/CutNormalization.lean) gives

```math
\mathrm{MA}_{\tilde w}(AS)=J\,\mathrm{MA}_w(S).
```

The slope map is $J^{2/d}L^{-T}$, whose absolute determinant is $J$. This works for singular measures too. If $|AS|=1$, the normalized mass is the average mass per unit volume on $S$.

The [cut theorem](P21481/CutGrowth.lean) fixes an exposed endpoint of a zero segment and a single tilt parameter $\delta$. Under local lower mass bounds around interior anchors, for every $M>0$ all sufficiently shallow cuts have normalized mass above $M$ for every chart with $|AS|\ge 1$. Packing more disjoint polar patches forces the average mass to grow.

In the [bounded ray example](P21481/OriginalRayData.lean) the original extension $g$ is finite everywhere. Its zero set is the negative ray through $e$. Every slope over the complement of the open unit ball lies on the boundary of the convex support, which has volume zero. The contact-set identification uses the decomposition direction of [Rockafellar’s sum rule](P21481/ContactRigidity.lean).

Add $P(x)=\max(\|x\|-1,0)^2/2$. Its [zero set](P21481/ExteriorPenalty.lean) is the closed unit ball. Its [Hessian](P21481/ExteriorHessian.lean) is positive definite outside. A quantitative support inequality gives a direct proof of [positive mass](P21481/ModifiedMass.lean) on every open ball centered outside, even when $g$ is nonsmooth.

The [combined theorem](P21481/RayContinuation.lean) treats $d=a+3$ with $a$ a positive integer. The zero set of $g+P$ ends at $-e$. On interior balls the old slopes are still supporting slopes, so the local lower mass bounds persist. The cut theorem now gives divergence at $-e$ for every choice of enclosing radius. See the final five statements in the [type report](verification/phase1-types.txt).
