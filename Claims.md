# Statement inventory · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031)

Each row tracks a complete statement. Partial results in HISTORY.md do not close a row. See the [additional arguments](REVIEW.md#additional-arguments) and [literature inputs](GUIDE.md#what-is-assumed).

| Source | Kind | Label | Statement SHA-256 prefix | Status |
|---|---|---|---|---|
| introduction.tex 70 | theorem | th:local | 10b5f6546e9b9652 | proved by local_regularity in LongAxes.lean, including both pointwise rates and closed-ball diameter bounds |
| introduction.tex 159 | theorem | th:liouville | b8c43880d81e882d | [growth and rigidity](#growth-and-rigidity-at-positive-density) |
| introduction.tex 364 | theorem | th:unique | e2092f1ea79e7462 | phase 1 proved in MedianRates and FullSupport, given the McCann transport and using Figalli off zero only for full support |
| introduction.tex 405 | theorem | th:range | af61360fcd38406f | phase 1 proved by distribution_range in DistributionRange.lean with the McCann transport and ContactSum. realize_normal_dimension proves existence for every admissible j without literature assumptions |
| uniqueness.tex 13 | lemma | lem:regions | d5ce8eab6136ab24 | proved for the given transport potential via ConvexRegions, GradientRegions and MedianRates |
| scale.tex 50 | lemma | lem:exposed | 90327c2af479e959 | proved in OneSided.lean with effective domain and open test sets |
| scale.tex 172 | lemma | lem:normal-mass | f0e630c74410d686 | proved in JohnMass.lean in adjoint coordinates with fixed ball volumes retained |
| compression.tex 3 | lemma | lem:compression | 06a0339f2565dcf0 | proved in Compression.lean for the common SectionBlowup sequence |
| long-axes.tex 3 | lemma | lem:long | 49239a9def5d07cd | proved by long_axis_count in LongAxes.lean on the common SectionBlowup sequence |
| contact.tex 15 | theorem | th:dimension | 6c6d7a2f4fe72b17 | proved by contact_dimension in ContactDimension, including the tangent mass limit |
| monotonicity.tex 59 | lemma | lem:views | ef4b855a6a582022 | proved by [affine_views](P21481/Views.lean). See the [principal image formula](P21481/PrincipalViewLaw.lean) and [angular support](P21481/AngularRepresentation.lean) |
| monotonicity.tex 109 | proposition | pr:height-limit | 341b31f01af245ea | proved for the selected views. [Convergence in original coordinates](P21481/OriginalFunctionalLimit.lean) proved for the chosen views via [affine scaling](P21481/SectionFunctionalScale.lean) and [normalized convergence](P21481/NormalizedFunctionalLimit.lean). [Two-sided comparison](P21481/LimitFunctionalBounds.lean) proved. [Local absolute continuity](P21481/LimitFunctionalAC.lean) proved. [Angular dissipation sign and equality](P21481/HeightLossIntegral.lean) proved. [Derivative identity](P21481/HeightDissipationAE.lean) proved. [Monotonicity and projection rigidity](P21481/HeightLimit.lean) follow from the [moment bound](P21481/HeightMomentBound.lean). The proofs use the subsequence reindexed by natural numbers and evaluate the bodies only at positive heights. |
| height-limit.tex 34 | lemma | lem:cutoff | 4f309623a1a269e8 | proved by [cutoff_lemma](P21481/CutoffLemma.lean). See [gradient convergence](P21481/LimitHeightGradientAE.lean) and the [uniform variation bound](P21481/GradientVariation.lean) |
| projected-law.tex 17 | proposition | pr:project | 04e5a72ddfe05724 | phase 1 proved by [projected_equation](P21481/ProjectedEquation.lean) for every positive scaling of the selected self-adjoint limit map. Only the lower-rank power concavity implication uses [Brunn–Minkowski](P21481/OpenBrunnMinkowski.lean). See [fiber identities](P21481/FiberPush.lean), [conjugate](P21481/ProjectedConjugate.lean) and [singleton](P21481/CommonProjectionZero.lean). |
| projection.tex 18 | lemma | lem:plateau | cbcc1f106ab98866 | [proved in phase 1](P21481/PlateauLemma.lean) with Alexandrov, scalar Brascamp–Lieb and Brunn–Minkowski on subspaces |
| variance.tex 13 | lemma | lem:bl | d1e452fe3d3589e9 | [proved from scalar Brascamp–Lieb](P21481/VectorVarianceLemma.lean) |
| variance.tex 53 | lemma | lem:ball | ef9a6dae3611b329 | [proved from Alexandrov and scalar Brascamp–Lieb](P21481/BallLemma.lean) |
| gap.tex 18 | lemma | lem:propagation | 91f5c7a65d2b5cd6 | [proved in phase 1](P21481/PropagationInHeight.lean) with the three subspace inputs of the plateau lemma |
| linear-stability.tex 8 | lemma | lem:replacement | fa813feb2cdfc747 | [proved in phase 1](P21481/ReplacementSupremum.lean) with [four literature inputs](#derivative-estimates) |
| linear-stability.tex 63 | lemma | lem:modes | cba5737b869dde9d | [proved in phase 1](P21481/ModesLemma.lean) for classical polar solutions using spherical harmonic separation. [Global conclusion including zero](P21481/ModesGlobal.lean) |
| linear-stability.tex 130 | corollary | cor:preliminary | 94b4b15a6b0d8343 | [proved in phase 1](P21481/PreliminaryRigidity.lean) by preliminary_rigidity and exact_critical_rigidity. See [inputs and normalization](#preliminary-rigidity) |
| cone-reflection.tex 24 | lemma | lem:reflection | ba3e3df0f71cf215 | [proved in phase 1](P21481/ConeReflection.lean) by cone_reflection |
| spectrum.tex 43 | lemma | lem:least | 047954623f8c54ed | [proved in phase 1](P21481/LeastDimension.lean) by least_dimension. See [the proof and inputs](#least-dimension) |
| spectrum.tex 117 | proposition | pr:split | 0704256bd76f3eb3 | [proved in phase 1](P21481/AxisSplitting.lean) by axis_splitting. See [quantifiers and inputs](#splitting-on-one-solution) |
| short-plane.tex 10 | lemma | lem:short-plane | 08fe923edc8fb5ed | [proved from splitting](P21481/ShortPlane.lean) · [proof guide](#uniformly-bounded-projections) |
| profiles.tex 28 | corollary | cor:cylinder | 38a9bb68c04d9bb3 | [proved as a corollary of the stated Liouville branch](P21481/CylinderOfLiouville.lean) · [independent proof from splitting and dependency scope](#the-liouville-branch-and-the-cylinder) |
| fast.tex 10 | proposition | pr:fast | a0dcbed97dac605b | phase 1 proved by [realize_fast](P21481/RealizeFast.lean) · [spherical normalization](#spherical-normalization) · [higher ranks and plane selection](#identifying-the-fast-plane) · [entire solution](#continuity-and-the-entire-solution) · [endpoint estimates](#bracketing-the-axial-ratio) · [uniform bounds](#uniform-bounds-at-level-one) · [contraction](#uniform-section-contraction) · [section product](#the-section-volume-product) · [axial order](#axial-order-on-ellipsoids) · [Dirichlet solutions](#solving-on-a-centered-domain) · [limit equation](#passing-the-equation-to-the-limit) · [compactness](#compactness-on-expanding-domains) · [limit and growth estimates](#selecting-the-fast-block) |
| ray.tex 16 | proposition | pr:ray | 06a8446e2764ac7d | proved by ray_realization and rayDomain_frontier. See [clause-by-clause correspondence](RAY.md) |
| range.tex 94 | lemma | lem:contact | 22609ab1296693e3 | phase 1 proved by contact_rigidity in ContactRigidity with ContactSum |
| contours.tex 7 | corollary | cor:contours | d8a2cf74a579596c | phase 1 proved by quantile_contour_properties and boundary_contours with ContactSum. A single homeomorphism sends every boundary-case region and contour to the stated translated ball and sphere |
| inverse-scale.tex 11 | corollary | cor:inverse | 09b043600f6163c3 | phase 1 proved by inverse_slope_scale and inverse_rank_scale, with ContactSum only for the distribution function |
| inverse-scale.tex 36 | proposition | pr:flat | 7842970d5f33b811 | phase 1 proved by [support_flatness](P21481/SupportFlatness.lean), [flat_optimal](P21481/FlatOptimal.lean), [no_stronger_flatness](P21481/FlatStrict.lean) and [quadratic_separation_interior](P21481/QuadraticSeparation.lean). Upper bound and interior criterion use ContactSum |
| tangent.tex 13 | theorem | th:tangent | c1c11c892af8921e | [phase 1 proved](#the-tangent-at-the-median) · [Lean statement](P21481/MedianTangent.lean) |
| tangent.tex 41 | theorem | th:contrast | 8486fbc7aed5270a | [phase 1 proved](#small-density-contrast) · [Lean statement](P21481/MedianContrast.lean) |
| tangent.tex 119 | corollary | cor:oscillation | e21512f9ddf764c1 | [phase 1 proved](#vanishing-lower-mean-oscillation) · [Lean statement](P21481/MedianOscillation.lean) |
| cones.tex 7 | theorem | th:cone-shape | a62a7179d3959d91 | proved by cone_shape in PrescribedCone.lean for j ≥ 2 and 2j < d-1, including all intervals and positive-curvature sections. ConeJacobianBounds discharges the determinant premise in ConeDetReduction |
| planar.tex 10 | theorem | th:planar | ad511d1aae5da392 | [proved in phase 1](#the-planar-logarithmic-asymptotic) · [Lean](P21481/PlaneLogAsymptotic.lean) |
| planar.tex 128 | lemma | lem:plane-green | 12943408078f536d | [proved in phase 1](#the-planar-green-identity) · [Lean](P21481/PlaneGreen.lean) |
| log-balance.tex 133 | corollary | cor:planar-transverse | 5a4f8c63493868a1 | [proved in phase 1](#the-transverse-length) · [Lean](P21481/PlaneTransverseCorollary.lean) |

## Phase 1

Prove the new arguments of v4 relative to prior literature. Record external
results as explicit hypotheses, with their source and use. In particular,
the transport results start from the convex potential and gradient law
supplied by McCann as cited in introduction.tex. Existence of that transport
is outside phase 1. An assumption on a new assertion of v4 does not close it.

### Alexandrov weak continuity

[Figalli, *The Monge–Ampère Equation and Its Applications* (2017)](https://doi.org/10.4171/170), cited in contact.tex for weak continuity. The [explicit hypothesis](P21481/AlexandrovWeakContinuity.lean) says that under locally uniform convergence of finite convex functions on the whole space, their Alexandrov measures converge on nonnegative continuous compactly supported tests to a locally finite Alexandrov measure of the limit. [CylinderLimitMass](P21481/CylinderLimitMass.lean) uses it to identify the slope measure after an independent computation of the test integrals.

### th:unique

* McCann, Main Theorem (introduction.tex). The inputs hc and hlaw
  specify convexity and the gradient pushforward of the given potential.
* [Figalli, Theorem 1.1](https://doi.org/10.1016/j.na.2018.05.008)
  (uniqueness.tex, extension through rank zero). In full_support_homeomorphism
  the parameter figalli requires differentiability on the punctured ball
  under full support. No extension at zero or inverse continuity is assumed.
* median_scale_local_density and median_scale_convex_support prove the
  singleton and both rates without figalli. The former takes the local
  density bounds around the entire median set. The latter takes the
  convex support and density bounds on its bounded pieces.

### lem:contact and th:range

Rockafellar, Convex Analysis, Theorem 23.8, as cited in range.tex.
ContactSum assumes the decomposition of a slope of the restriction of
the finite continuous dual potential to the closed convex support into
an unrestricted slope and an outer normal. The contact set for the
extension is identified with these restricted slopes in ext_contact.
The assumption is used in contact_rigidity, then boundary_output,
median_fiber and rank_image. The singleton median input follows from
median_scale_convex_support. No range theorem from prior literature
is assumed.

### pr:project

The classical Brunn–Minkowski inequality is invoked in the proof of the
projected equation in projected-law.tex. [OpenBrunnMinkowski](P21481/OpenBrunnMinkowski.lean)
states the open-set version in positive dimension. For two nonempty open
sets of finite measure, the dimension root of the measure of any open
finite-measure set containing their convex combination bounds the
corresponding combination of the two roots from below. This follows from
the usual inequality by monotonicity of measure.

[FiberWeightConcave](P21481/FiberWeightConcave.lean) proves the required
inclusion from convexity of the original domain. [ProjectedWeightShape](P21481/ProjectedWeightShape.lean)
verifies finiteness and identifies the exponent for the same weight as
in the volume formula. Only the lower-rank implication takes the
Brunn–Minkowski hypothesis.

### lem:ball

[AlexandrovExpansion](P21481/AlexandrovExpansion.lean) records Alexandrov’s
classical theorem in finite-dimensional Euclidean coordinates. See
[J. H. G. Fu, introduction, equation (1)](https://arxiv.org/pdf/0908.0278#page=1)
for the formulation. We use the locally convex case on open convex sets.
The reference measure is additive Haar measure, which differs from Lebesgue
measure in orthonormal coordinates by a positive constant.

The input supplies a quadratic approximation with little-o remainder
almost everywhere. [InverseHessiansAE](P21481/InverseHessiansAE.lean)
applies it separately to the projected height and its finite conjugate.
The identification of the linear terms, uniform slope estimates, inverse
identity and strict positivity of the Hessians are proved in Lean.

[SupportHessianSphere](P21481/SupportHessianSphere.lean) applies the
same Alexandrov input to the support function in the ambient space.
Polar integration and homogeneity transfer the conclusion to sphere
measure. The proof also identifies the gradient as a contact point and
the radial vector as a kernel vector.

[AngularTraceAE](P21481/AngularTraceAE.lean) also applies the same
Alexandrov input to the power potential after proving its convexity.
It derives the Hessian change of power and the trace identities.

### Variance and the projected ball

[WeightedVarianceBound](P21481/WeightedVarianceBound.lean) now follows from [scalar Brascamp–Lieb](P21481/WeightedVarianceOfScalar.lean). This unnormalized estimate allows any center attaining the inequality and any almost everywhere upper bound on the energy.

[ProjectedBallOfScalar](P21481/ProjectedBallOfScalar.lean)
proves the implication in the projected setting with gauge and closed
epigraph identities. It takes the two density alternatives from the projected
equation after Brunn–Minkowski in lower rank.

[The ball lemma](P21481/BallLemma.lean) treats arbitrary positive log-concave weights. It derives the [convexity of the gauge on its effective domain](P21481/GaugeDomain.lean) and [the closed epigraph identity](P21481/GaugeEpigraph.lean) from the convex body hypotheses. For the reverse inclusion at level $t^{d+1}$, first show membership in $sK$ for every $s>t$, then use closedness as $s$ decreases to $t$. This also works when the origin is on the boundary. [Measurability of the zero extension](P21481/GaugePowerInterior.lean) follows from continuity of the logarithm on the open cone.

The following three reductions are checked for the unnormalized inequality.
The intended base measure is Lebesgue measure. Each reduction applies to
any base measure for which its premise holds.

1. [Exhaustion](P21481/WeightedVarianceOfCompact.lean) cuts the open domain into compact convex bodies. For bounded tests one can clip the centers, take a convergent subsequence and use Fatou.
2. [Extension](P21481/WeightedVarianceOfExtended.lean) replaces both convex potentials and the test by globally Lipschitz functions. They agree with the originals on a neighborhood of the body, preserving derivatives and second-order expansions. The extended test can grow linearly outside the body.
3. [Quadratic regularization](P21481/WeightedVarianceOfRegularized.lean) adds $δ‖y‖^2/2$ to the potential. Both the exponential weight and the [inverse Hessian energy](P21481/ShiftInverseTrace.lean) decrease, so the same majorant works for every $δ>0$. [Fatou with moving centers](P21481/RemoveQuadraticWeight.lean) removes this perturbation.

For Lebesgue measure the [smoothing argument](P21481/WeightedVarianceOfSmoothCompact.lean) now reduces [RegularizedVarianceBound](P21481/RegularizedVarianceBound.lean) to [SmoothCompactVariance](P21481/SmoothCompactVariance.lean). See the localization step below.

### Passing to the limit at fixed δ

[BoundedVarianceLimit](P21481/BoundedVarianceLimit.lean) gives a sufficient
criterion for the last approximation step on a compact body. It allows
the weights, test maps, Jacobians and Hessians to vary together. It requires
the variance estimates for the approximants, their almost everywhere
convergences, uniform test and derivative bounds, and an integrable
majorant for the weighted energy bound.

For a nonnegative Hessian $C$, the inverse of $C+δI$ has norm at most
$1/δ$. Applying this estimate to the residual at the limiting solution gives
[convergence of the inverse applied to moving vectors](P21481/ShiftedInverseLimit.lean).
If the Jacobians have norm at most $K$ in dimension $k$, the
[trace is bounded by $k K^2/δ$](P21481/ShiftedTraceBound.lean).
The [integral argument](P21481/ApproximateVariance.lean) uses the lower
limit of the approximating energies, avoiding any measurable choice of
pointwise Hessian witnesses.

### What a second derivative kernel must reproduce

At an Alexandrov point, subtract the affine part of the potential at $x$
and divide the remainder at $x+tu$ by $t^2$. The resulting functions
[converge uniformly on the unit ball](P21481/UniformScaledJet.lean)
to the quadratic form divided by two. [Integration against a signed kernel](P21481/ExpansionKernelLimit.lean)
removes the affine terms when its zeroth and first moments vanish.
If the kernels also reproduce the Hessian on quadratic functions, the
[vector limit](P21481/HessianKernelLimit.lean) follows in every direction.

[SecondExpansion.mollified_hessian](P21481/MollifiedHessian.lean) verifies
this limit for an explicit [normalized bump](P21481/UnitMollifier.lean).
For a continuous potential $V$ on a finite-dimensional real inner product
space, write

```math
V_t(x) = \int \rho(u) V(x+tu)\,du.
```

At any point $x$ of second-order expansion with matrix $C$, the classical
Hessians satisfy $D^2V_t(x)v \to Cv$ for every $v$ as $t$ decreases to zero.
The [two differentiations](P21481/SmoothAverageTwice.lean) move onto the
kernel, contributing a factor $t^{-2}$. Two [integrations by parts](P21481/SecondKernelIBP.lean)
give all three [moment identities](P21481/SecondKernelMoments.lean).
No differentiability of $V$ away from $x$ is needed.

The same smoothing [preserves convexity](P21481/SmoothAverageConvex.lean).
For $K$-Lipschitz data it preserves the Lipschitz bound and has
[uniform error at most $K|t|$](P21481/MollifiedPotential.lean).
The smoothed Hessian is positive semidefinite, so shifting by $δI$
gives an [inverse](P21481/ShiftedInverse.lean). Its energy is
[measurable](P21481/MeasurableShiftedEnergy.lean) even for a merely
measurable Jacobian field.

### How the two potentials are smoothed

[WeightedVarianceOfSmoothCompact](P21481/WeightedVarianceOfSmoothCompact.lean)
combines the reductions for additive Haar measure. The proof
[moves the density into the integrand](P21481/RegularizedFlatWeight.lean)
before smoothing both $U=-\log w$ and $V$ at scale $1/(n+1)$.
The [uniform bound for the weights](P21481/CompactWeightBounds.lean)
and the [variance limit](P21481/VariancePotentialLimit.lean)
allow both potentials to return to their original values. The Lipschitz
test stays fixed throughout this step.

### Localization by a distance penalty

[The localization theorem](P21481/WeightedVarianceOfSmoothGlobal.lean)
reduces the compact estimate to [SmoothGlobalVariance](P21481/SmoothGlobalVariance.lean).
We use distance in place of squared distance so the added potential stays
globally Lipschitz for each fixed index. With $m=n+1$, the
[penalty](P21481/DistancePenalty.lean) is $m$ times the distance to the
body smoothed at scale $m^{-2}$. Its error relative to $m$ times the
distance is at most $1/m$. Hence the [exponential factor](P21481/DistancePenaltyLimit.lean)
converges to the indicator even on the boundary.

[Gaussian domination](P21481/CompactWeightIntegrable.lean) controls the
whole-space energy. [Restricting the loss before clipping the centers](P21481/LocalizeVariance.lean)
allows the test to grow outside the body.

### Scalar Brascamp-Lieb

The [literature input](P21481/ScalarBrascampLieb.lean) is the scalar
whole-space inequality for a twice continuously differentiable potential
with positive definite Hessian. We use [Carlen, Cordero-Erausquin and Lieb,
Theorem 1.1](https://webusers.imj-prg.fr/~dario.cordero/Docs/articles/Carlen_CE_Lieb_IHP.pdf#page=2)
at $p=2$ with identical tests. This version explicitly covers locally
Lipschitz square-integrable tests. The Lean input only needs globally
Lipschitz tests. The mean supplies the required center. Multiplying both
sides by the total mass removes probability normalization. In orthonormal
coordinates the constant scaling of Haar measure cancels as well.

Lean checks [square integrability](P21481/CompactWeightSquare.lean),
[positivity of the full Hessian and the inverse comparison](P21481/DropHessianTerm.lean),
and [the scalar estimate in each coordinate](P21481/ScalarCoordinateBound.lean).
[Summing over an orthonormal basis](P21481/VectorVarianceCoordinates.lean)
produces the vector inequality and the trace. The
[projected ball proof](P21481/ProjectedBallOfScalar.lean) now uses only the
scalar literature input and Alexandrov’s theorem beyond its geometric and
measure hypotheses.

### The probability mean

For a test taking values in the ambient space, [variance_lemma](P21481/VarianceLemma.lean)
uses the inverse of the positive definite Alexandrov Hessian almost everywhere.
The [normalization argument](P21481/NonsmoothBrascampLieb.lean)
transfers the inequality to the probability measure supported in the open
domain. The [mean minimizes the loss](P21481/MeanMinimizesLoss.lean) by the
squared norm identity. No finiteness of the energy integral is needed.

[The full vector statement](P21481/VectorVarianceLemma.lean) allows different
dimensions for domain and target. For a unit vector $e$ in the domain, apply
the previous estimate to $y\mapsto \langle a,Z(y)\rangle e$ for each target
basis vector $a$. [Rademacher’s theorem on the open domain](P21481/AeDiffTest.lean)
justifies the chain rule almost everywhere. The [rank-one trace identity](P21481/ProjectionEnergy.lean)
then recovers the energy of the rectangular Jacobian by summation.
The zero-dimensional domain is handled separately.

### Roundness in the original metric

[Dyadic projected rigidity](P21481/DyadicProjectedBall.lean) uses the
equality case for the limiting functional and the projected transport law.
It yields full rank and a centered ball. [Returning to the ambient space](P21481/PhysicalRoundUnit.lean)
fixes the radius at one half for unit diameter. [Every positive level](P21481/DyadicRoundSections.lean)
is then the corresponding power dilation of that ball.

### From diameters to scalar normalization

Along a full-rank sequence, the [determinant limit](P21481/FullRankVolumeLimit.lean)
gives a positive limit for $V_i/ℓ_i^d$. The [higher-rank estimate](P21481/HigherRankScale.lean)
does the same for $t_i/(ℓ_i V_i)$. Their product determines the
[scale limit](P21481/PlateauScale.lean) of $ℓ_i/t_i^β$ without further extraction.
The [change of normalization](P21481/ScalarRoundLimit.lean) preserves local
uniform convergence in height.

### The radius coefficient

For round limits with radius $r v^{1/(d+1)}$, the [limiting height](P21481/RoundHeight.lean)
is $G(y)=(‖y‖/r)^{d+1}$ on the entire space. Its gradient has norm
$a ‖y‖^d$ with $a=(d+1)/r^{d+1}$. The preimage of the open ball of
radius $a$ is the open unit ball. The radial reference mass of that
target ball is $a$, so [the gradient law fixes $a$](P21481/RoundGradientMass.lean)
as the unit ball volume $ω_d$. Hence $r=((d+1)/ω_d)^{1/(d+1)}$.

[ScalarSectionRadius](P21481/ScalarSectionRadius.lean) derives this
identity using the previously proved limiting gradient law. It requires
convergence of scalar sections and convergence against compactly supported
tests for their Monge–Ampère measures.

### Returning to the original functional

[ScalarSectionLimits](P21481/ScalarSectionLimits.lean) starts with the two
measure bounds from the manuscript and Hausdorff convergence to round
scalar sections. [ScalarViewData](P21481/ScalarViewData.lean) transports
the bounds to the rescaled potentials. The determinant of the slope
dilation equals the rank dilation, so both the reference measure and
the functional retain their normalization. [Boundedness at height one](P21481/ScalarSectionBound.lean)
follows from diameter convergence. The resulting limit of the original
functional is written as the integrated section volume and strict polar
mass of the round family.

### Recovering potentials from sections

For normalized convex potentials with the stated section families,
[the comparison estimate](P21481/PotentialComparison.lean) bounds the error
at $x$ by $δ + η ‖x‖$ when the Hausdorff error is at most $η$ over
$[δ,M]$ and the large section cuts off the maximizing heights.
[One common cutoff](P21481/RoundTailHeight.lean) works on a bounded rank
set for round limiting sections. Applying the estimate in both directions
gives [locally uniform convergence](P21481/RoundPotentialLimit.lean).
The radial instance follows below.

### Scalar plateau limits

The [radial potential](P21481/ModelRadial.lean) is the explicit power
in equation (radial) with density constant one. Its [section formula](P21481/ModelRadialSections.lean)
follows from the support inequality for the dual power and surjectivity
of the radial gradient. [ScalarPlateauLimits](P21481/ScalarPlateauLimits.lean)
proves all three scalar conclusions simultaneously given locally uniform
convergence to round sections of initially unknown radius coefficient.

### From dyadic ratios to a round subsequence

[DyadicRoundSubsequence](P21481/DyadicRoundSubsequence.lean) extracts
a locally uniformly convergent family of round scalar limits from the
original pinching bounds and dyadic ratios. [AffinePlateauRound](P21481/AffinePlateauRound.lean)
transfers the original functional before applying the projected equation
and the equality case. [RoundViewScale](P21481/RoundViewScale.lean)
returns to scalar coordinates.

### The plateau lemma for the original sequence

[PlateauSectionConvergence](P21481/PlateauSectionConvergence.lean) applies the
extraction argument to every subsequence after discarding an initial segment
so the error is at most one half. Each has a further subsequence with the
same limiting radius. The [compact interval criterion](P21481/LocalLimitSubsequences.lean)
then gives local uniform convergence in Hausdorff distance on all positive heights.

[PlateauLemma](P21481/PlateauLemma.lean) combines this with the potential
and functional limits. Its family $K_i(v)$ records the original compact
sections at heights $t_i v$. The choices of heights are arbitrary.
The three literature inputs are explicit hypotheses on the subspaces
that arise from the limit of affine normalizations.

For the passage to propagation, [PolarFunctional](P21481/PolarFunctional.lean)
constructs the compact sections directly from the potential at every positive
height. [DyadicFunctionalLimit](P21481/DyadicFunctionalLimit.lean) shows that
if the dyadic ratios about moving heights tend to one, the values there
converge to the radial model value. This uses the same three literature
inputs as the plateau lemma.

**Two steps toward propagation.** For any positive tolerance $a$ and
sufficiently small mass error, [uniform doubling](P21481/UniformPolarStep.lean)
gives $P(2t)\le (1+a)P(t)$ simultaneously for every positive height.
The proof passes to affine limits and uses their monotonicity and strict
positivity at height one. The [finite plateau test](P21481/FinitePlateauTest.lean)
shows that, given a target accuracy, some finite range $|n|\le m$ suffices
for testing the ratios $P(2^n t)/P(t)$ near one. Its conclusion is closeness
of $P(t)$ to the radial value. [Iteration](P21481/HeightWindowBounds.lean)
bounds intermediate values in terms of the endpoints of a dyadic interval.

### Propagation in height

Fix $0<δ<1/2$ and write $p_*$ for the [positive radial value](P21481/RadialFunctionalPos.lean).
For the normalized problem on a fixed space with Haar measure, the
[proof](P21481/PropagationInHeight.lean) chooses $A=2^{2m}$, $0<q<1$
and a positive error threshold before quantifying over potentials and heights.

* If $P(t)≤(1-δ)p_*$, then $P(At)≤(1-q)P(t)$.
* If $P(t)≥(1+δ)p_*$, then $P(t/A)≥(1+q)P(t)$.

A failure of either implication would give a dyadic interval on which
the endpoint values are too close. The [intermediate ratios](P21481/NarrowWindow.lean)
then pass the finite plateau test at the geometric midpoint. The
[midpoint estimate](P21481/MidpointControl.lean) excludes both offending
endpoint values. The [scalar argument](P21481/PropagateWindow.lean)
handles a zero initial value before taking any ratios.

### Qualitative stability in the growth gap argument

The [uniform height bound](P21481/UniformHeightBound.lean) follows from
John coordinates and the volume estimate. By [iteration](P21481/HeightIteration.lean),
a value at or above the upper threshold would contradict that bound. If
$P$ has a positive lower bound, a value at or below the lower threshold
would contradict it by iteration in the opposite direction.

Consequently [height control](P21481/UniformHeightControl.lean) applies
even at [moving heights](P21481/MovingHeightLimit.lean). The plateau lemma
gives [local uniform convergence](P21481/MovingPotentialLimit.lean) after
rescaling. For any $η>0$, sufficiently small mass error now implies

$$ |u(x)-U_{\rm rad}(x)| < η \|x\|^{1+1/d} \qquad (x\ne 0). $$

In [the Lean theorem](P21481/QualitativeStability.lean) the mass tolerance
is chosen before the potential and its positive lower bound. The
[unit sphere reduction](P21481/RadialUnitScale.lean) uses height
$\|x\|^{1+1/d}$. This result covers the qualitative estimate in gap.tex.
The [linear rate](#preliminary-rigidity) is now proved in phase 1. See [growth and rigidity](#growth-and-rigidity-at-positive-density) for the classification.

### From one low height to growth on every large sphere

For the normalized equation, [LowHeightGrowthGap](P21481/LowHeightGrowthGap.lean)
starts with a single height $t$ at which $P(t)≤2p_*/3$. With the propagation
constants $A,q$ at $δ=1/3$, put
$$ ξ=\min\{γ/2,-\log(1-q)/\log A\}. $$
The [volume estimate](P21481/SectionVolumeLoss.lean) holds for every $s≥t$.
To pass between consecutive geometric heights we use monotonicity of the
sections and the estimate at the larger endpoint.

If $u≤M$ on the ball of radius $R$, the supporting plane at $x$ evaluated
at $2x$ puts [all slopes over the half-ball](P21481/HalfBallSlopes.lean)
in $K_M$. Thus $R/4≤|K_M|$. The [growth bound](P21481/GrowthOfVolumeLoss.lean)
follows with exponent $a=1/(γ-ξ)>1+1/d$.

[QualitativeGrowthGap](P21481/QualitativeGrowthGap.lean) chooses $a$ before
the desired accuracy and the potential. For sufficiently small mass error,
either the maximum on every sufficiently large sphere exceeds $c(u)R^a$,
or the global relative error is below the requested accuracy. For zero mass
error this gives [radial equality or faster growth](P21481/ExactRadialOrGrowth.lean).
The proof uses the three literature inputs of the plateau lemma. It does
not identify the fast exponent or the limiting subspace in the classification theorem.

### Spherical harmonics

The [modes lemma](P21481/ModesLemma.lean) concerns classical solutions on
the punctured space. [RadialLinearSolution](P21481/RadialLinearSolution.lean)
records the equation multiplied by $dr^2$, with two radial derivatives
continuous in the uniform norm on the compact sphere. The angular Laplacian
is the Hessian trace of the radially constant extension at radius one.

**Literature input.** [SphericalHarmonicSeparation](P21481/AngularLaplacianPair.lean)
uses a standard consequence of [Dai and Xu, *Spherical Harmonics*](https://arxiv.org/pdf/1304.2585),
Theorems 1.3 and 4.5 and Corollary 8.5. Polynomial density and harmonic
decomposition give a nonzero harmonic pairing for each nonzero continuous
trace. Integration against this harmonic defines a bounded linear functional.
Self-adjointness gives the eigenvalue $-j(j+d-2)$ when applied to the
angular Laplacian of any twice continuously differentiable trace.

**Lean proof.** The [radial derivative estimate](P21481/RadialTraceDerivative.lean)
lets us [project the equation](P21481/ProjectedModeVanish.lean). The
[indicial equation](P21481/EulerRoots.lean) has distinct real roots and
neither equals $1+1/d$. Two [first integrals](P21481/EulerFirstIntegral.lean)
recover the two powers. Comparing radii $r$ and $2r$ isolates
[each coefficient](P21481/TwoPowerCoefficient.lean). The growth bound on
all positive radii forces both to vanish. Separation then gives zero on
every sphere. No value at the origin is required.

### Local replacement

[The value estimate](P21481/ReplacementValueEstimate.lean) applies when $W$
lies between $a|x-x_0|^2$ and $b|x-x_0|^2$ after subtracting its supporting
plane, and the error after removing an affine function from $U$ is at most
$δ≤ar^2/16$. At height $ar^2/8$ the [tilted section](P21481/TiltedSection.lean)
contains a ball of radius $cr$ and its closure lies in the closed half-ball.
The constant $c$ is chosen from $a,b$ before the radius and potentials.

[Two explicit inputs](P21481/ZeroBoundaryConvex.lean) specialize
[De Philippis and Figalli, v1](https://arxiv.org/pdf/1310.6167v1),
Lemma 2.7 and Theorem 2.9, to zero boundary data. The prescribed measure
is the Alexandrov measure of a convex function on a neighborhood of the
closed section. [Comparison](P21481/DirichletReplacementBound.lean) with
the zero-boundary solution multiplied by $1±ε$ suffices because the slope
measure scales by the corresponding $d$-th powers. After restoring the
plane, the replacement has the same Alexandrov measure as $W$ and
differs from $U-ℓ$ by at most $aεr^2/2$ for $0≤ε≤1/2$.

This proves the value estimate under the stated quadratic hypotheses.

### The radial model on the annulus

[AnnularReplacementValue](P21481/AnnularReplacementValue.lean) specializes the
comparison to the paper’s $W$ on any ball in $1/2<|x|<2$. The constants
are fixed before the ball, the affine correction and the perturbed potential.
The result includes equality of Alexandrov measures on the smaller ball.

[RadialAnnulusQuadratic](P21481/RadialAnnulusQuadratic.lean) derives both
quadratic estimates on the closed annulus. For a radial profile $f$ and
$m=f'(|x|)/|x|$, the [tangent plane error](P21481/RadialPlaneSplit.lean)
splits into the one-dimensional Taylor remainder and
$m(|x||y|-⟨x,y⟩)$. The squared distance has a matching decomposition.
[SecondOrderRemainder](P21481/SecondOrderRemainder.lean) and the
[power derivatives](P21481/RadialPowerDerivatives.lean) control the first
term even when the line segment between the points leaves the annulus.

### Normalizing the replacement section

[NormalizedAnnularReplacement](P21481/NormalizedAnnularReplacement.lean)
constructs a zero boundary solution and a normalizing map for its own
domain. Here $U$ already includes the affine correction. The map sends
$y$ to $L(y-x)$, where $x$ is the center of the original ball. The
transformed domain contains the open unit ball and lies inside the open
ball of radius $3/2$. The bounds on $rL$ are uniform in $x,r,U$.

1. The [axial map](P21481/AxialSquareRoot.lean) contracts the radial
   direction by $1/\sqrt d$ and fixes the tangent space.
2. The [quadratic approximation](P21481/RadialQuadraticApprox.lean)
   controls the remainder uniformly. Its proof compares the change of
   radius with the [radial projection](P21481/RadialIncrementSquare.lean).
3. The [sublevel inclusions](P21481/QuadraticSublevelSandwich.lean) use the
   quadratic levels $3h/4$ and $3h/2$ for $h=Ar^2$. Their ratio allows
   [one linear map](P21481/NormalizeQuadraticSection.lean) to give both
   inclusions.
4. The [annular normalization](P21481/AnnularNormalization.lean) chooses
   $A$ before the ball and the perturbation. The comparison proof then
   bounds the zero boundary replacement error by $4Aεr^2$.


### The density in the replacement argument

Write $ω$ for unit ball volume and $p=1/d$. At $y≠0$ the
[gradient](P21481/ModelGradient.lean) is $ω^{-p}‖y‖^{p-1}y$.
Its [derivative](P21481/RadialFieldDerivative.lean) multiplies the radial
direction by an extra factor $p$ compared with tangent directions.
[Injectivity](P21481/RadialFieldInj.lean) and the
[determinant](P21481/ModelDet.lean) give the
[Alexandrov measure](P21481/ModelRadialMass.lean) on every measurable
subset avoiding zero.

The normalized domain contains the unit ball. Testing the inverse map
at opposite points of radius $1/2$ gives $‖L^{-1}‖≤4$. Thus the
[composed density](P21481/NormalizedDensityBounds.lean) admits bounds
independent of the section.

### Why the volume factors cancel

Let $T=L^{-1}$, $F(z)=x+Tz$ and $t=(|\det T|^2)^{1/d}$.
For the replacement $v$, put $V(z)=v(F(z))/t$. The map sending slopes
of $V$ back to slopes of $v$ has absolute determinant $t^d/|\det T|$,
which equals $|\det T|$. The [measure transformation](P21481/BalancedMass.lean)
therefore gives, for every measurable subset $A$ of the normalized domain,

```math
\mathrm{MA}_V(A)=\int_A \rho(F(z))\,dz.
```

The [normalized replacement equation](P21481/NormalizedReplacementEquation.lean)
includes both this identity and the uniform density estimates.

### Interior regularity

The phase-one input [AlexandrovInteriorHalf](P21481/AlexandrovInteriorHalf.lean)
uses the Hessian part of [De Philippis–Figalli, v1, Theorem 2.19](https://arxiv.org/pdf/1310.6167v1#page=18)
at exponent $1/2$. Its hypotheses require a normalized convex domain,
zero boundary values, the Alexandrov equation and a positive density with
uniform lower, upper and Hölder bounds.

The [application](P21481/NormalizedReplacementRegular.lean) verifies
these hypotheses. In particular, the diameter is at most three, so the
Lipschitz bound $M$ gives a Hölder bound $2M$. The
[regular replacement](P21481/RegularAnnularReplacement.lean) selects
the constants before the ball and perturbation. The [inner radius](P21481/SectionInnerRadius.lean)
and [pullback](P21481/SectionPullbackTwice.lean) give twice continuous
differentiability after restoring the supporting plane.

### Hessian estimates on the original ball

For the [annular replacement](P21481/AnnularHessianReplacement.lean),
write $u$ for the normalized potential. After restoring the plane,
the [chain rule](P21481/TiltedHessian.lean) gives

$$
D^2V(y)=t L^* D^2u(L(y-x)) L.
$$

The [map estimates](P21481/SectionMapBounds.lean) give $‖L‖≤P/r$
and $‖L^{-1}‖≤Qr$. Comparing the volume of the image of the unit
ball with that of the radius $Qr$ ball gives the
[height bound](P21481/SectionHeightBound.lean) $t≤(Qr)^2$.
Thus $t‖L‖^2≤Q^2P^2$, uniformly in the radius. The normalized
Hölder estimate then gives

$$
‖D^2V(y)-D^2V(z)‖≤M\sqrt{‖y-z‖/r}.
$$

These bounds concern $V$ itself after the affine term in the hypothesis
has been subtracted from $U$.

### From the Alexandrov measure to uniform ellipticity

The [local density argument](P21481/HessianAbsDetOfDensity.lean)
starts with a convex twice continuously differentiable function and a
continuous density positive at the point in question. The gradient
image has measure at most the integral of the absolute Jacobian.
Comparing the two densities on shrinking balls forces the absolute
Jacobian to be positive at the point. The inverse function theorem now
gives local injectivity, so the same comparison with equality gives
the pointwise formula.

Convexity gives [nonnegative Hessian](P21481/LocalHessianNonneg.lean).
If the density is bounded below by $a>0$ and the Hessian norm is at
most $B$, each eigenvalue is at least $a/B^{d-1}$ by the product
formula. The [resulting theorem](P21481/EllipticAnnularReplacement.lean)
gives $\det D^2V=\det D^2W$ and uniform ellipticity on the smaller ball.

### Linearizing the determinant

The [linearization theorem](P21481/DeterminantLinearization.lean)
takes two symmetric operator fields $A,B$ with equal determinant,
a common positive lower bound $mI$, norm bound $R$ and scaled
half-Hölder estimates. It produces a linear functional on operators
at each point. Suppressing the point, the formula is

```math
L(H)=\int_0^1 D\det(A+t(B-A))[H]\,dt.
```

The [fundamental theorem of calculus](P21481/MeanDifferential.lean)
gives $L(B-A)=0$. For a segment member $T$ and $v=Ty$,
the [rank-one determinant formula](P21481/DeterminantRankOneDerivative.lean)
gives $D\det(T)[v\otimes v]=\det(T)\langle Ty,y\rangle$.
Thus $L(v\otimes v)\ge m^{d+1}‖v‖^2/R^2$. The
[operator norm and continuity estimates](P21481/MeanDifferentialBounds.lean)
use smoothness of the determinant on a compact operator ball.

### Derivative estimates

[Replacement with sup norms](P21481/ReplacementSupremum.lean) gives
the statement in the manuscript for $d≥2$. The affine function is
$k+⟨g,y⟩$. The assumption that the absolute errors are bounded above
makes their real supremum $E$ finite. All constants are chosen before
the ball, the perturbation, the affine function and the density error.

The four explicit phase-one inputs are [zero-boundary comparison and
Dirichlet existence](#local-replacement), [interior regularity](#interior-regularity)
and the [homogeneous interior Schauder estimate](P21481/InteriorSchauderHalf.lean)
from [Gilbarg and Trudinger, Chapter 6](https://doi.org/10.1007/978-3-642-61798-0).
The last input concerns a linear equation on a ball with bounded,
uniformly elliptic coefficients of Hölder exponent $1/2$.

The [radial Hessian bounds](P21481/RadialAnnularEllipticity.lean)
and the [replacement estimates](P21481/EllipticAnnularReplacement.lean)
provide common bounds on the smaller ball. [Linearization and rescaling](P21481/SchauderEqualDet.lean)
give the derivative estimates for their difference. The
[pointwise theorem](P21481/ReplacementLemma.lean) accepts any upper
bound for the initial error. Taking [separate suprema](P21481/ScaledSupSum.lean)
costs at most a factor of three. In [unit ball coordinates](P21481/UnitBallHessianBounds.lean)
the Hessian of $z↦V(x+rz)/r^2$ has uniform ellipticity and Hölder bounds.

### From values to slopes

Write $d=\dim E$, $κ=1+1/d$. Suppose $|u(x)-W(x)|\le Kε\|x\|^κ$
for all nonzero $x$. The [slope estimate](P21481/LinearSlopesOfValue.lean)
bounds $\|p-\nabla W(x)\|$ by $Cε\|x\|^{1/d}$ for **every** supporting
slope $p$. The constant and the smallness threshold are uniform in $u,x,p$
once $K$ is fixed.

At a unit vector, [improve the affine approximation](P21481/ImproveAffineFit.lean)
on balls of radius $s^2$. The residual is at most $Mεs^3$ and
[the accumulated tilt](P21481/AffineFitDecay.lean) stays of order $ε$.
At the [last scale](P21481/LastScaleSlope.lean), test the supporting
plane in the direction of the slope error. For general $x$, the
[dilation](P21481/EntireDilation.lean) preserves the measure inequalities
and [fixes the radial model](P21481/TangentModel.lean).

This implication combines with the [high branch value estimate](P21481/HighBranchLinear.lean).

### Normalized errors

If the uniform linear value estimate fails, [qualitative stability](P21481/QualitativeStability.lean)
still bounds the relative errors by a sequence tending to zero.
[Take their suprema](P21481/NormalizeValueFailure.lean) $A_i$ and dilate
about the origin so that a point of error larger than $A_i/2$ in relative
units lies on the unit sphere. This works even if the supremum is never attained.

The [resulting sequence](P21481/ValueFailureSequence.lean) satisfies
$A_i>0$, $A_i\to0$, $ε_i/A_i\to0$. The normalized errors
$F_i=(v_i-W)/A_i$ satisfy $|F_i(x)|\le\|x\|^κ$ everywhere.
Any locally uniform limit off the origin inherits this growth bound. If it
solved the linearized equation, the [modes lemma](P21481/ModesLemma.lean)
would force it to vanish. Uniform convergence on the unit sphere
[then contradicts the lower bound](P21481/ExcludeRadialLinearLimit.lean).

[Compactness](P21481/NormalizedErrorCompact.lean) now gives a convergent
subsequence. Eventually $ε_i\le A_i$, so the slope estimate applies with
pinching parameter $A_i$ and value constant one. Along a segment, a supporting
plane bounds the upper right slope of $W-v_i$. [Integration along the segment](P21481/SlopeErrorAlongSegment.lean)
in both directions yields a [local Lipschitz bound](P21481/ErrorLipschitz.lean)
for $F_i$ independent of $i$. The growth estimate handles the origin.
[Arzelà–Ascoli](P21481/ErrorAscoli.lean) then applies.

[The combined argument](P21481/NonlinearLimitOfValueFailure.lean) produces
a limit that cannot solve the linearized equation if the value estimate
fails. The second derivative argument below rules out such a limit.

### Passing to the linearized equation

Fix a point where the replacements and the model have equal Hessian
determinants. If $D^2((V_i-W)/A_i)$ tends to $D^2Z$ there, then
$D\det(D^2W)[D^2 Z]=0$. The [operator lemma](P21481/DeterminantLimitKernel.lean)
uses the Fréchet derivative on varying directions. The
[application to replacements](P21481/ReplacementLimitEquation.lean)
commutes the Hessian with subtraction and scalar multiplication.
This implication still requires convergence of the second derivatives.
The compactness result above provides convergence of the functions.

### The radial coefficient

At $x=rθ$ with $r>0$ and $\|θ\|=1$, the inverse of the model Hessian
is a positive multiple of $I+(d-1)θ\otimes θ$.
[Compute this inverse](P21481/ModelHessianInverse.lean), then
[decompose the variation into rank-one operators](P21481/MixedRankDerivative.lean).
The [kernel condition](P21481/ModelLinearizedTrace.lean) becomes

$$\Delta Z(x)+(d-1)D^2 Z(x)[θ,θ]=0.$$

[The limit theorem](P21481/ReplacementLimitTrace.lean) gives this equation
at any point of second derivative convergence for the normalized replacements.

### The polar equation

For each radius $r>0$, extend the spherical trace $θ\mapsto Z(rθ)$
to the punctured space by making it constant on each ray. Differentiate
the [normalization map](P21481/DirectionAcceleration.lean) twice, then
[sum over an orthonormal basis](P21481/AngularTraceSum.lean).
The [polar Laplacian formula](P21481/PolarLaplacian.lean) converts the
Cartesian equation above to

$$d r^2 Z_{rr}+(d-1)r Z_r+\Delta_{\mathbb S} Z=0.$$

The [radial derivatives](P21481/RadialDerivativeFamilies.lean) vary
continuously in the uniform norm on the sphere. This gives exactly the
[solution notion](P21481/RadialSolutionOfTrace.lean) used by the modes lemma.
The [application to local replacements](P21481/RadialSolutionOfLocalReplacements.lean)
allows a different neighborhood and sequence at each nonzero point.
The next argument verifies these local hypotheses after dilation.

### Second derivative compactness

The [fixed-radius Schauder input](P21481/NormalizedSchauder.lean) uses the
Hölder seminorm part of the classical interior estimate in Gilbarg and
Trudinger, Chapter 6. It concerns a homogeneous linear equation on a ball.
The earlier bound on the sizes of the derivatives alone would not give
equicontinuity of the Hessians.

1. [Linearize the replacement equation](P21481/NormalizedReplacementAtUnit.lean)
   on a ball about a unit vector. The normalized differences have bounded
   gradients and Hessians with a common Hölder modulus for their Hessians.
2. [Extract subsequences](P21481/LocalHessianCompact.lean) on a smaller
   closed ball. [Pass twice to the derivative](P21481/IdentifyHessianLimit.lean)
   to identify both limits. The normalized replacement error tends to zero
   because $ε_i/A_i\to0$.
3. [Obtain the trace equation](P21481/UnitLimitTrace.lean) at a unit vector,
   then [undo the dilation](P21481/ScaledLimitTrace.lean). Both second
   derivative terms acquire the same factor.
4. [Conclude](P21481/HighBranchLinear.lean) by the modes lemma and the
   slope estimate. For $D=1$ it suffices that $\inf_{s>0} P(s)>0$.

### Preliminary rigidity

The [corollary](P21481/PreliminaryRigidity.lean) applies to finite convex
potentials with minimum zero at the origin. For a fixed ambient Euclidean
space and Haar measure, the exponent loss, error threshold and linear
constant are chosen **before** $D>0$, the error and the solution.
No growth assumption enters the alternative.

* [Normalize the density](P21481/NormalizeDensity.lean) by dividing the
  potential by $b=D^{1/d}$. The Alexandrov measure is divided by $D$.
* [Combine the branches](P21481/NormalizedPreliminary.lean). A positive
  lower bound for the height functional gives the linear estimate.
  Otherwise the fixed one-third deficit occurs at some height and the
  [volume loss and faster growth](P21481/LowHeightGrowthGap.lean) follow.
* [Restore the original units](P21481/RestoreDensityBounds.lean).
  The model is $U_D=bW$, the linear error is at most $C b ε$ and
  $K_s(bv)=bK_{s/b}(v)$. The power loss is unchanged.
* For the exact measure, an eventual bound $U(x)\le M R^{1+1/d}$ on
  every sphere of radius $R$ [excludes faster growth](P21481/CriticalGrowthExcludesGap.lean).
  The first alternative at zero error gives $U=U_D$ everywhere.

The proof uses the subspace inputs of the plateau argument (Alexandrov,
scalar Brascamp–Lieb and open-set Brunn–Minkowski), [spherical harmonic
separation](#spherical-harmonics), the [replacement inputs](#derivative-estimates)
and the [Hölder part of interior Schauder](#second-derivative-compactness).
These are hypotheses in the Lean statements.

### Reflection direction

For the proper open cone, project $-x$ onto its closure and normalize the sum of $x$ and the projection. This gives a unit vector $e$ in the cone with nonnegative pairing against the entire cone. A supporting slope $p$ with zero pairing at a nonzero upper half-space point would also support at its translate by $-e$.

Why can we use local information on this potentially unbounded contact set? [Interior growth](P21481/ConjugateInteriorGrowth.lean) bounds the linear functional given by $e-p$ from above by a constant minus a positive multiple of the norm. Adding a small quadratic term on a large closed ball then gives a [nonzero exposed contact](P21481/ExposedInsideContactCap.lean) away from the boundary. [Strict slope positivity](P21481/StrictSlopeOfLocalization.lean) is conditional on local exposed contacts forcing singleton contact sets. The proof below discharges this hypothesis. The [weight estimate](P21481/ConeWeightContraction.lean) controls contraction and translation of slopes for the packing argument.

### Weighted localization

[WeightedLocalization](P21481/WeightedLocalization.lean) proves that if a contact point away from the origin is exposed even in a small closed ball, it is the only contact for its supporting slope. The argument uses the projected mass identity and concavity of a positive power of the weight.

Suppose there were a second contact. A tilted section near the exposed point would then accommodate arbitrarily many disjoint translates of a polar patch. Each translate contains an affine copy of the inner section’s slopes, contracted by $1/32$. The translation vector belongs to the closed cone by the polar inclusion. Thus each copy retains a fixed fraction of the original weighted mass. The [integral estimate](P21481/WeightedCopyBound.lean) uses measurable supersets, so it requires no measurability assumption on the slope image.

[Summing the copies](P21481/WeightedPatchPacking.lean) and applying the radial density bounds away from zero gives a [uniform upper bound](P21481/RadialPackingLimit.lean) on their number, a contradiction. This proves [strict directional positivity](P21481/StrictSlopeOfProjectedMass.lean) from the projected equation. The next step passes from individual slopes to a uniform estimate.

### Hemisphere comparison

Let $S$ reflect across the plane normal to $e$. For a unit vector $x$ in the upper hemisphere put $t=\langle e,x\rangle$ and $y=x-(t/2)e$. The point $y$ belongs to the closed upper half of the annulus with radii $1/2$ and $2$. On this compact set the [closed graph of supporting slopes](P21481/UpperAnnulusSlopeGap.lean) gives a uniform positive lower bound $b$ for their pairing with $e$.

The supporting inequality at $y$ gives $F(x)-F(y)\ge bt/2$. The same inequality at $Sx$ gives $F(y)\ge F(Sx)$. This proves the [hemisphere estimate](P21481/HemisphereReflectionGap.lean), including equality at the equator.

### Cone reflection

[The reflection lemma](P21481/ConeReflection.lean) applies to the data of the [projected equation](P21481/ProjectedEquation.lean). In positive codimension take the exponent of the weight to be $1/(d-k)$. The proof works for any positive exponent for which the resulting power is concave.

Suppose the open projected domain is proper and its closure is a cone. Use the direction and the hemisphere estimate above. Compare $F$ with

$$V(x)=(1+\delta)F(Sx)+c\langle e,x\rangle-\delta M.$$

* [Choose a single margin](P21481/ReflectionMargin.lean) for all positive $\delta$. On the open subset $H$ of the upper half-ball where $V>F$, the map $p\mapsto (1+\delta)Sp+ce$ adds a vector in the closed cone to each slope at $Sx$. Its weight cannot decrease.
* [Compare supporting slopes](P21481/HalfBallSlopeComparison.lean) on $H$. The transformed slopes belong to the slope image of $F$ on $H$. Their [weighted mass](P21481/ExpandingWeightBound.lean) grows by at least the volume factor $(1+\delta)^k$. But $H$ and $SH$ have equal radial mass. [This forces](P21481/NoExpandingReflection.lean) $H$ to be empty.
* [Let the perturbation tend to zero](P21481/SlopeAtZeroFromComparison.lean). Since $F$ is nonnegative and vanishes at zero, the resulting inequality makes $ce$ a supporting slope there. This contradicts the singleton zero subdifferential.

### Minimal domains

For a continuous family of physical sections write $D(C)$ for the closure of their union over positive heights. [Projection](P21481/SectionDomainProjection.lean) identifies this set with the closure of the projected open domain in ambient coordinates. [Unboundedness](P21481/ProjectedDomainUnbounded.lean) follows because a bounded domain has finite weighted mass, while the radial mass of a ball grows linearly with its radius.

Here is an alternative to minimizing the volume of a recession cone. Work in a compact collection of such families of the same long dimension, each containing zero at every height. Assume the collection is closed under the changes of base height used below.

1. Below a given domain choose an [inclusion-minimal domain](P21481/MinimalCompactDomain.lean). For each closed set $F$, the condition $D(C)\subseteq F$ is [closed](P21481/SectionDomain.lean). Thus every descending chain has a lower bound by compactness.
2. A [change of base height](P21481/SectionDomainRebase.lean) divides the domain by the diameter at that height. Diameters are arbitrarily large. Convexity and the presence of zero imply that every such contraction with divisor at least one lands inside the original domain. Minimality forces equality. This makes the [minimal domain a cone](P21481/CompactFamilyHasCone.lean).
3. [Reflection](P21481/LongDomain.lean) now fills the minimal long space. It lies inside the original long space, so equality of dimensions forces equality of spaces. The original projected domain is open, convex and dense there, hence [fills that space](P21481/CompactFamilyFillsLongSpace.lean). Its [weight is constant](P21481/FullSpaceWeightConstant.lean) by monotonicity along rays.

The next argument constructs the limit family and allows the long dimension to vary across it.

### Late section limits

For each index $i$, let $U_i$ specify the admissible potentials, so rotated representatives can be included. For a potential $f$ and a positive height $t$, write $K_t$ for its conjugate section. The [physical chart](P21481/PhysicalChart.lean) sends $v$ to $K_{tv}/\mathrm{diam} K_t$. In Lean the parameter $v$ ranges over the positive reals.

The [limit family](P21481/LateFamily.lean) is the intersection over $n$ of the closures of the charts with $i\ge n$ and $t/s_i\ge n$. A [diagonal selection](P21481/TailDiagonal.lean) gives the equivalent description by sequences with both quantities diverging. Normalizing the potential reduces the [subsequence argument](P21481/PhysicalChartSubseq.lean) to the existing compactness theorem for height sections. Thus the family is [compact](P21481/LateFamilyCompact.lean), each section contains zero and [the diameter at height one is one](P21481/LateFamilyUnitDiameter.lean).

For any fixed $h>0$ with positive limiting diameter, replace $t$ by $th$ in the original sequence. The height ratio still diverges. The [finite formula](P21481/PhysicalChartRebase.lean) passes to the limit, so $v\mapsto C(hv)/\mathrm{diam} C(h)$ [belongs to the same family](P21481/LateFamilyRebase.lean).

[The dimension argument](P21481/LeastDimensionFillsSpace.lean) permits other family members to have more long axes. The minimal closed domain lies inside the chosen one. Once reflection identifies it with its long space, inclusion and the lower bound on dimension force equality. The construction below supplies the projected data for every member.

[Nonemptiness](P21481/LateFamilyNonempty.lean) follows for positive thresholds if each admissible class includes a normalized entire potential satisfying the two mass bounds with error at most one half. The lower mass estimate gives positive section diameters by the John inclusions. Choosing $t_i=(i+1)s_i$ and passing to a subsequence produces a member.

Define the [long dimension](P21481/LongDimension.lean) by the rank of the linear span of the closed union of the sections. The unit diameter excludes dimension zero, and a minimum exists. If this closed union is the closure of a nonempty relatively open projected domain in $W$, its span is exactly $W$. Consequently [every minimizer fills its projected space](P21481/LeastProjectedFull.lean) provided each member satisfies the domain conditions proved in [LongDomain](P21481/LongDomain.lean) from the projected equation. The dimension bound follows below.

### Dimension drop

Write $V=|K_t|$, $a=\mathrm{diam} K_t$ and $\gamma=d/(d+1)$. The [mass estimate](P21481/DiamVolumeLower.lean) gives $t/a\le 2V$. Under the strict power loss, [choose thresholds](P21481/LossThreshold.lean) so that $V\le \delta_i t^\gamma$ above the threshold, with $\delta_i=1/(i+1)$. [Rotations](P21481/RotatedInputs.lean) preserve both inequalities. The cancellation $\gamma(d+1)=d$ gives

$$
\frac{V}{a^d}\le 2^d\frac{V^{d+1}}{t^d}\le 2^d\delta_i^{d+1}.
$$

Thus the limiting section at height one has zero ambient volume. It is convex and contains the origin, so [its span is proper](P21481/SectionSpanRank.lean). [All heights give the same span](P21481/LateSpanAtOne.lean). Hence [the minimum dimension lies between one and d−1](P21481/RotatedLateRankDrop.lean). The [coordinate formula](P21481/ChartLimitCoordinates.lean) identifies the physical limit with the image of the affine limit after dividing by its image diameter at height one.

### The equation in the long space

Assume the pinching errors tend to zero and are at most one half. Under the strict power loss in dimension $d>1$, [the theorem](P21481/LeastProjectedEquation.lean) applies to **every** limit of minimum dimension. The external input here is the open-set Brunn–Minkowski inequality on subspaces.

1. [Select a realizing sequence](P21481/LateProjectedMember.lean) and [pass to affine coordinates](P21481/ChartProjectedMember.lean). The physical limit is unchanged along the subsequence.
2. [Project the equation](P21481/AffineProjectedMember.lean). The resulting [data](P21481/ProjectedMember.lean) identify the span of the physical sections and imply the domain conditions used in the minimality argument.
3. [Apply minimality and reflection](P21481/FullProjectedMember.lean). The projected domain fills the long space $W$. A positive concave root on all of $W$ is constant. Write $c$ for the resulting weight and $F=G^*$ for the conjugate.

With Haar measure $\nu$ on $W$ and projected sections $K(v)$, we obtain

```math
|B(v)|=c\,\nu(K(v)),\qquad c\,\nu(\partial F(S))=d_0\,\mu_{\mathrm{rad}}(S)
```

for every positive height and measurable $S$, with finite positive $c,d_0$. The next argument uses this equation directly.

### Descent in the long space

For $k≥2$, [both conclusions of the least-dimension lemma](P21481/LeastHigherDimension.lean) follow by a second application of the volume-loss dichotomy.

* [Normalize the exact equation](P21481/NormalizedProjectedPotential.lean) on $W$. By [duality](P21481/FullEpigraphSection.lean), its sections represent the given bodies after scaling. Each diameter-normalized chart [embeds as a change of base height](P21481/EmbeddedChartRebase.lean) of the original limit.
* If this solution had strict power loss, it would have a limit of rank less than $k$. [Compactness and the span bound](P21481/EmbeddedLimitRank.lean) give an ambient limit of at most that rank, [contradicting minimality](P21481/MinimalExcludesLoss.lean).
* [Qualitative stability](P21481/RadialOfNoLoss.lean) at arbitrarily small error now forces the radial model. Unit diameter [fixes the radius](P21481/ScaledRadialUnitSections.lean) at $v^{1/(k+1)}/2$. The constant density [cancels from the volume ratio](P21481/RoundWeightedVolume.lean), giving $v^{k/(k+1)}$.

This route avoids an independent growth estimate.

### Least dimension

[Theorem `least_dimension`](P21481/LeastDimension.lean) chooses thresholds for a sequence of normalized solutions with vanishing pinching errors bounded by one half and a common positive power loss. It gives a nonempty family, a positive minimum dimension $k<d$ and the following identities for **every** minimizing limit and **every** associated affine view at positive heights.

```math
C(v)=\overline B_W\!\left(0,\tfrac12 v^{1/(k+1)}\right),
\qquad \frac{|B(v)|}{|B(1)|}=v^{k/(k+1)}.
```

Here $W$ is the long space, $C$ denotes the physical limit and $B$ the affine limit. The [affine projection theorem](P21481/AffineProjectedMember.lean) supplies the relation between the two. The literature inputs are open-set Brunn–Minkowski on ambient subspaces and, on subspaces of the long space, the same three inputs as for the plateau argument (Alexandrov expansion, scalar Brascamp–Lieb and open-set Brunn–Minkowski).

For $k=1$, the radial reference density is constant. [Monotonicity and surjectivity of slopes](P21481/LineSlopeInterval.lean) bound the slope image of the open segment from zero to $x$ inside the segment from zero to a supporting slope at $x$. The reverse inclusion holds for the image of the closed segment. The endpoints have zero mass. Comparing lengths [determines the slope](P21481/RankOneExact.lean) and [successive bisection](P21481/QuadraticOfLinearSupport.lean) gives the centered quadratic. For $k≥2$ use [descent](#descent-in-the-long-space). Both cases share the [normalization and volume calculation](P21481/LeastPowerLaws.lean).

### Propagation of the axis ratio

Write $\rho(s)=\ell_{k+1}(s)/\ell_1(s)$, with axes in decreasing order. In Lean the index of the next axis is $k$, since indexing starts at zero.

1. [Nested bodies](P21481/NestedAxes.lean) with the stated ellipsoid inclusions have $\ell_j(s)\le B\ell_j(Hs)$ for every $j$. The frames may rotate. A [common test direction](P21481/AxisCrossDirection.lean) lies in the first $j$ directions of the old frame and is orthogonal to the first $j-1$ directions of the new one.
2. Assume $q\ell_i(s)\le B\ell_i(Hs)$ for the first $k$ axes and that the product of all lengths grows by at most $Cq^k$. [Cancelling the first k factors](P21481/NextAxisBound.lean) bounds the growth of the next length by $CB^{d-1}$. Hence $q\ge 2CB^d$ gives [contraction by one half](P21481/NestedAxisContraction.lean).
3. For $s\le r\le Hs$, the inclusions $K_s\subseteq K_r\subseteq HK_s$ give [the bound](P21481/SectionAxisBetween.lean) $\rho(r)\le HB^2\rho(s)$. [Iteration](P21481/SectionAxisDecay.lean) gives power decay at all subsequent heights if the estimates in step 2 hold whenever the ratio is below a threshold and the initial ratio meets that threshold.

The next two sections address plane convergence and the centered projection bound.

### Convergence of the long planes

Suppose the first $k$ lengths at height $s$ are at least $c$ times the longest one. Let $P_s$ project onto their span. For every $s\le r\le Hs$, [the rotation estimate](P21481/SectionPlaneRotation.lean) gives

```math
\|P_s-P_r\|\le \frac{2HB^2}{c}\,\rho(s).
```

The proof [bounds each projection on the other plane’s orthogonal complement](P21481/PlaneCrossEstimate.lean) using the two section inclusions and [combines the bounds](P21481/ProjectionGapBound.lean). It does not require continuous choices of individual axes.

If the ratio halves at each step, the bounds are summable. [Geometric interpolation](P21481/GeometricWindowLimit.lean) covers every intermediate height. The limit [is an orthogonal projection](P21481/ProjectionLimitRange.lean). When two projections differ by less than one in operator norm, each restricts to an injection on the other range, so [the rank stays equal to k](P21481/LongPlaneRank.lean).

[The combined theorem](P21481/SectionPlaneLimit.lean) assumes the initial small ratio, the long-axis bounds and the determinant estimate. The centered projection estimate below supplies the relative long-axis bound when the ratio is small.

### Centered projections of late sections

[The uniform estimate](P21481/LateCenteredProjection.lean) starts with the sequence of solutions and literature hypotheses of the least-dimension lemma. Fix the outer radius $B$ of the normalized ellipsoid coordinates. There are thresholds $N,T,\eta$ such that for $i\ge N$, $t\ge Ts_i$ and $\ell_{k+1}/\ell_1\le\eta$, every admissible principal frame satisfies

$$
P_{E_t}K_t\supseteq\overline B_{E_t}(0,a(t)/4),
\qquad \ell_j(t)\ge a(t)/(4B)\quad(1\le j\le k).
$$

Here $a(t)$ is the diameter and $k$ is the minimum dimension. The estimate allows all orthogonal rotations.

* [Thin sections](P21481/NormalizedSectionThin.lean) stay within $B\ell_{k+1}/\ell_1$ of the long plane after diameter normalization. A [subsequence of the planes](P21481/ThinPlaneSubsequence.lean) converges to a plane containing the limiting section. Minimality forces equality with its span.
* The [least-dimension profile](P21481/LeastAxisProfile.lean) gives radius $1/2$ there. [Transfer under changes of body and plane](P21481/ProjectedBallTransfer.lean) recovers radius $1/4$ in the moving planes. [Diagonal selection](P21481/UniformLateTest.lean) makes the thresholds uniform.
* [Interpolation](P21481/ProjectedBallBetween.lean) also controls a nested section at intermediate heights when the projection moves sufficiently little.

## Entry into the small axis regime

Let $A$ be a section divided by its diameter and let $K$ lie in a $k$-plane. For any admissible frame with outer radius $B$, the [axis estimate](P21481/AxisRatioDistance.lean) gives

```math
\frac{\ell_{k+1}}{\ell_1}\le 4B\,d_H(A,K).
```

Choose a [unit vector](P21481/TransverseAxis.lean) among the first $k+1$ principal directions whose image is perpendicular to the plane. Two points of the inner ball separated by that vector give a transverse segment. After normalization, [each endpoint](P21481/NormalDistanceBound.lean) lies within $d_H(A,K)$ of the plane. The [outer diameter bound](P21481/AxisOuterDiameter.lean) converts this to the displayed estimate.

[Passing to a minimum-dimensional limit](P21481/LateAxisEntry.lean) gives an arbitrarily small ratio at arbitrarily large indices and relative heights, for every admissible frame at the chosen section.

## Growth of the long axes

Fix $H>1$ and put $q=H^{1/(k+1)}$. Under the minimum-dimension and roundness conclusions, sufficiently late sections with sufficiently small next-axis ratio satisfy

$$
a(Ht)\ge (q/2)a(t),\qquad B\ell_j(Ht)\ge(q/8)\ell_j(t)\quad(1\le j\le k).
$$

1. The [uniform test](P21481/UniformThinTest.lean) reduces a failure to a sequence whose limiting dimension is exactly $k$.
2. The [diameter ratio](P21481/ChartDiameterLimit.lean) converges to the diameter of the limiting section at $H$. Its radius is $q/2$, so the [uniform diameter estimate](P21481/UniformDiameterGrowth.lean) follows.
3. [Nesting](P21481/SectionAxisBetween.lean) controls the next-axis ratio at $Ht$ by $HB^2$ times its initial value. Taking a smaller initial threshold lets us apply the centered projection estimate there. [Comparison with the diameter](P21481/LongAxisGrowth.lean) yields the [simultaneous bounds](P21481/UniformLongGrowth.lean) in any admissible frames.

## Volume and determinant growth

The physical limit may lie in a proper subspace and have zero ambient volume. To recover the volume ratio, use the same affine normalization for both sections. The [Jacobian](P21481/RealPreimageVolume.lean) cancels, and the limiting normalized section at height one has nonempty interior. [Continuity of volume](P21481/MovingRealVolume.lean) now gives [convergence of the ratio](P21481/AffineSectionRatio.lean) along the [subsequence producing the projected member](P21481/ChartProjectedVolume.lean).

Under the least-dimension profile, for each fixed $H>1$ write $q=H^{1/(k+1)}$. For sufficiently late thin sections the [uniform estimate](P21481/UniformVolumeGrowth.lean) and [frame comparison](P21481/FrameVolumeBounds.lean) give

$$
\frac{|K_{Ht}|}{|K_t|}\le 2q^k,\qquad
\frac{|\det L_{Ht}|}{|\det L_t|}\le 2B^d q^k.
$$

The [determinant theorem](P21481/UniformDeterminantGrowth.lean) writes the last bound as $(2B^d8^k)(q/8)^k$ to match the long-axis estimate. Only the thresholds depend on $H$.

## Splitting on one solution

[The proposition](P21481/AxisSplitting.lean) concerns the normalized equation in dimension $d>1$. Fix the positive exponent $\xi$ from the loss estimate $|K_t|\le C(u)t^{1-1/(d+1)-\xi}$ for large $t$. The density error threshold is chosen before the solution, its loss constant and its frames. The proof uses the [least-dimension inputs](#least-dimension) and open-set Brunn–Minkowski in subspaces.

The [conclusion](P21481/SectionFrames.lean) chooses $1\le k<d$ before the family of frames. It supplies admissible frames and applies to every family satisfying the two ball inclusions. In Lean the first $k$ axes have indices $j<k$, and index $k$ denotes the next axis.

1. [Choose the height multiplier](P21481/SplitHeight.lean) so the relative axis contracts by at least a factor of two. Take common thresholds for the three estimates above.
2. [Undo the rotation](P21481/OriginalAxisEntry.lean) at the first small ratio. The [sequence argument](P21481/SequenceAxisSplit.lean) selects one original solution on which all the estimates apply.
3. [Iterate](P21481/IterateSplitting.lean) to get power decay at every sufficiently large height and convergence of orthogonal projections in operator norm. Once the power bound falls below the threshold, the centered projection and long-axis estimates apply directly at every such height.

## Fixed short slices

Let $V$ be the limiting long plane, $F=V^\perp$ and $k=\dim V$. Write $S(t)$ for the volume of the central slice $K_t\cap F$, measured inside $F$. The [first estimate of the short-plane lemma](P21481/ShortSliceVolume.lean) holds for all sufficiently large heights with constants independent of height.

$$
S(t)\asymp \frac{|\det L_t|}{a(t)^k}.
$$

The Lean proof uses parallel slices and Fubini. [Projection convergence](P21481/FixedProjectionBall.lean) transfers the centered ball to the fixed plane. For a compact convex body of diameter $R$ containing zero, suppose its projection contains the ball of radius $cR$ in $V$.

* At any base point $z$ with $\|z\|\le cR/2$, take midpoints of the central slice with a point above $2z$. This gives a translated half-sized copy in the slice at $z$.
* For any nonempty slice at $z$, choose a point above $-cz$. Convex combinations with weight $c/(1+c)$ on the slice give a scaled copy in the central slice.

[Integrating](P21481/CentralSliceIntegral.lean) these [two inclusions](P21481/SliceMassBounds.lean) compares ambient volume with central volume times $R^k$. [Frame bounds](P21481/FrameVolumeBounds.lean) then replace ambient volume by the absolute determinant. The doubling limit follows below. See [bounded projections](#uniformly-bounded-projections) below.

## Contracting the short slice

The [doubling reduction](P21481/ShortDoublingOfCore.lean) uses the fixed plane $F$ throughout. Write $B_j=L_t^{-1}K_{jt}$. The interior inclusion asks that for each $\delta>0$, eventually every $x\in F$ satisfying $\overline B(L_t^{-1}x,\delta)\subset B_2$ belongs to $K_t$.

A [uniform ball](P21481/FixedSliceInball.lean) of radius $r>0$ in $B_1$ has center in $L_t^{-1}F$. To find it, take the given inner ball and mix it with a point whose projection in physical coordinates points opposite to the projected center. For any $0<b<1$, contracting the larger slice toward this center with factor $1-b$ gives interior margin $br$. Applying the inclusion at that margin yields the [volume bounds](P21481/SliceContractionBound.lean)

$$
1\le S(2t)/S(t)\le (1-b)^{-\dim F}.
$$

[Sending the contraction loss to zero](P21481/DoublingLimitOfContractions.lean) gives the limit conditional on the interior inclusion.

## Mass forced by a missing point

Suppose $z\in F$ lies outside $K_t$ but the closed ball of radius $\delta$ around $L_t^{-1}z$ lies in $B_2$. In normalized coordinates the [inverse slope argument](P21481/CoreFailureBall.lean) gives a ball of radius $\delta/16$ in the slope image. [Changing coordinates](P21481/CoreFailureMass.lean) bounds its mass using ranks $w$ with

$$
\|L_t^*w\|\le 4t/\delta,\qquad \langle z,w\rangle> t/2.
$$

Once the two long projections differ by at most $1/2$ in operator norm, the [slice radius estimate](P21481/FixedSliceRadius.lean) implies $\|z\|\le 4B\ell_{k+1}$, with $B$ the outer radius in the frame bounds. Consequently $8B\ell_{k+1}\|w\|>t$. The [resulting sufficient mass bound](P21481/CoreOfRankBound.lean) is uniform in the missing point. The proof below uses a smaller set of ranks, retaining information about the missing point.

## Doubling on the fixed plane

[Two consequences of splitting](P21481/SplitShortSections.lean) hold on the same fixed plane $F$, with any Haar normalization on $F$.

$$
S(t)\asymp \frac{|\det L_t|}{a(t)^k},\qquad
\lim_{t\to\infty}\frac{S(2t)}{S(t)}=1.
$$

The second conclusion uses the following argument for the interior inclusion. Fix $\delta>0$ and suppose there is a missing point. In normalized coordinates write $y=L_t^{-1}z$. The [inverse slope ball](P21481/CoreFailureBall.lean) comes from ranks $x$ satisfying $\|x\|\le 4/\delta$ and $\langle y,x\rangle>1/2$.

1. The [long components of the center](P21481/FixedLongComponent.lean) tend uniformly to zero by the semiaxis gap. The [inner product bound](P21481/CoreTubeTail.lean) forces a short component of each rank to stay away from zero.
2. [Disjoint bands](P21481/FrameTailPacking.lean) give [small relative mass](P21481/FrameTailSmall.lean) for those ranks, even when $k=1$. The [normalized measure comparison](P21481/EntireRankUpper.lean) then [excludes a ball](P21481/FrameTailNoBall.lean) of the required radius in their slope image.
3. Hence the [interior inclusion](P21481/ShortCoreThreshold.lean) holds for sufficiently small axis ratio. [Contraction](P21481/ShortDoublingOfCore.lean) proves the [doubling limit](P21481/ShortSliceDoubling.lean).

The limit alone does not control the accumulated error over infinitely many doublings. The next argument gives a rate when at least two axes are long.

## A shrinking interior margin

Fix the limiting short plane $F$ and put $B_j=L_t^{-1}K_{jt}$. Assume $k\ge 2$ and $\ell_{k+1}/\ell_1\le D t^{-\nu}$, with all $k$ long axes comparable to the diameter as in splitting. The [rate theorem](P21481/ShortCoreRate.lean) gives, for all sufficiently large $t$,

$$
z\in F,\qquad \overline B(L_t^{-1}z,t^{-\alpha})\subseteq B_2
\quad\Longrightarrow\quad z\in K_t,
\qquad \alpha=\frac{\nu}{2(d+3)}.
$$

The theorem states existence of an exponent. The [scalar estimate](P21481/MarginPower.lean) chooses the displayed value. The ball is ambient, even though its center lies over the fixed slice.

**Why two axes?** Suppose the conclusion fails for a margin $\delta$. A [ball of slopes](P21481/TwoAxisFailure.lean) of radius $\delta/16$ must then come from a set of ranks on which [compression in two directions](P21481/TwoAxisGain.lean) gives a mass gain proportional to $\delta^{-(d+1)}$. Multiplying by the ball volume leaves [a factor proportional to $1/\delta$](P21481/GainBallThreshold.lean), contradicting the uniform mass bound for small $\delta$.

The [quantitative inclusion](P21481/QuantitativeCore.lean) needs $64B\ell_{k+1}\le\delta^{d+3}R$, where $B$ bounds the normalized section and $R$ is a common lower bound for the long axes. Taking $R=c\ell_1$ explains the choice of exponent. Along $t,2t,4t,\ldots$ the margins form a summable geometric sequence.

## Uniformly bounded projections

The [short-plane lemma](P21481/ShortPlane.lean) combines all three conclusions on the same plane $F=V^\perp$. The volume comparison and doubling limit hold for $k\ge 1$. For $k\ge 2$ there is a radius $R$ such that $P_F K_t\subseteq \overline B_F(0,R)$ for every $t>0$.

**First bound the slice.** Write $D(t)=\mathrm{diam}(K_t\cap F)$. Contract the doubled slice toward the center of an inscribed ball of normalized radius $r$. The [contraction estimate](P21481/SliceDiameterStep.lean) gives

$$
(1-t^{-\alpha}/r)D(2t)\le D(t).
$$

Put $A=1/(r(1-2^{-\alpha}))$. Starting at a sufficiently large $T$, [induction](P21481/DyadicDiameterBound.lean) bounds $D(t)$ by $C(1-A t^{-\alpha})$ at $t=2^n T$. Nesting fills the gaps. A [transverse direction](P21481/SliceAxisLower.lean) in the inscribed ball gives $r\ell_{k+1}\le D(t)$, so the distance of every point of $K_t$ from the moving long plane is uniformly bounded at large heights.

**Then bound the projection.** Fix $x\in K_t$. For any sufficiently large $s\ge t$, the projected ball in $V$ provides $y\in K_s$ with $P_Vy=-cP_Vx$ for a fixed $c>0$. Although $y$ may depend on $s$, its long component is prescribed. Choose $s$ so large that the projection operators differ by at most $1/(2(1+c\lVert P_Vx\rVert))$. The [tilt estimate](P21481/TiltedFiberBound.lean) now bounds $\lVert P_Fy\rVert$ independently of $x$. By convexity,

$$
\frac{cx+y}{1+c}\in K_s\cap F.
$$

The slice contains zero. Its diameter therefore controls the norm of this combination, and the [triangle inequality](P21481/BalancedFiberBound.lean) bounds $\lVert P_Fx\rVert$. The [argument](P21481/BoundedShortProjection.lean) allows the auxiliary height $s$ to depend on $x$, while the final radius is independent of both $x$ and $t$.

**Scope.** The manuscript deduces the projection bound by estimating the rotation rate after proving $a(t)\asymp t^{1/(k+1)}$. The argument above proves the stated lemma directly. The diameter growth law for the full sections remains a separate obligation in the classification proof.

## The dual cylinder

Assume the normalized potential satisfies the pinching and splitting hypotheses of the short-plane lemma, with $2\le k<d$. Let $V$ be the limiting long plane, $F=V^\perp$ and $D=\mathrm{dom} U^*$. The [cylinder identity](P21481/DualCylinder.lean) gives

$$
J=\overline{P_F D}=\overline D\cap F,\qquad
\overline{\partial U(\mathbb R^d)}=\overline D=V+J.
$$

Here $J$ is a compact convex body in $F$. The proof works with [positive sublevels of the conjugate](P21481/DualEffective.lean). Their union is exactly $D$. Every slope belongs to this union, and every interior point of a sublevel is a slope. The inscribed balls let us pass to closures.

1. By nesting, the next semiaxis stays bounded below. Its ratio to the longest tends to zero, so [the diameter tends to infinity](P21481/DiameterOfRatio.lean). The centered projected balls then [cover the entire long plane](P21481/FullLongProjection.lean).
2. Fix $x\in\overline D$ and $v\in V$. For each $0<b\le1$, choose $y\in D$ with $P_Vy=v/b$. The point $(1-b)x+by$ belongs to $\overline D$ and differs from $x+v$ by $b(P_Fy-x)$. Bounded short projections make this error tend to zero. This proves [translation invariance](P21481/TranslateFullProjection.lean).
3. Subtracting the long component now puts every projected point back in the closed domain. The [base](P21481/CylinderFullProjection.lean) is closed and bounded, convex, and has interior in $F$ because $D$ contains an open ball.

This proves the geometric conclusion of the two-scale corollary. The proof of the joint limit continues below.

## The short-direction limit

Let $F=V^\perp$ and let $J$ be the compact base above. Its [support function](P21481/BaseSupport.lean) is $h_J(z)=\sup_{p\in J}\langle p,z\rangle$. The [limit on the short plane](P21481/ShortSupportLimit.lean) holds locally uniformly in $z\in F$ as $t\to\infty$.

$$
\frac{U(tz)}{t}\longrightarrow h_J(z).
$$

The proof uses only convexity, nonnegativity, $U(0)=0$ and compactness of the closed projection of the effective domain. A [supporting slope at the endpoint](P21481/ShortIncrement.lean) gives the [upper bound](P21481/SupportIncrement.lean) for any starting point $a$ and any $t>0$.

$$
U(a+tz)\le U(a)+t h_J(z).
$$

For the lower bound, [choose a slope in the effective domain](P21481/SupportWitness.lean) whose pairing with $z$ is within $\varepsilon/2$ of the supremum. Continuity preserves the strict estimate on a neighborhood of $z$. The chosen slope belongs to some $K_A$, so at every nearby $w$ we have $U(tw)/t\ge\langle p,w\rangle-A/t$. The same $A$ works on the whole neighborhood.

For $H_t(x,z)=U(t^{k/(k+1)}x+tz)/t$, [every pointwise subsequential limit](P21481/CylinderRestriction.lean) satisfies

$$
H(0,z)=h_J(z),\qquad 0\le H(x,z)\le H(x,0)+h_J(z).
$$

This conditional statement does not establish existence of a joint limit. The next argument gives the reverse inequality under additional hypotheses.

## Why the limit splits

The [splitting theorem for candidate limits](P21481/CylinderLimitSplit.lean) starts with pointwise convergence of the two-scale potentials along a sequence. It uses the compact base and normalization from the preceding section and two additional inputs.

* On the long plane $V$, the limit satisfies $H(x)=c\lVert x\rVert^{1+1/k}$ with $c>0$.
* The slope image of the whole space has positive Haar measure. The slope image of the complement of $V$ has measure zero.

Then for $x\in V$ and $z\in V^\perp$,

$$
H(x+z)=H(x)+H(z)=c\lVert x\rVert^{1+1/k}+h_J(z).
$$

**How the lower bound works.** Put $D=\mathrm{dom} H^*$ and $G(p)=\sup_{y\in V}(\langle y,p\rangle-H(y))$. [Power growth](P21481/FiniteConjugatePower.lean) makes $G$ finite everywhere.

1. [Density](P21481/SlopesDenseCarrier.lean). Some positive sublevel of the conjugate has positive volume, hence interior. Enlarge it to contain any prescribed point of $D$. Interior points are attained slopes. Every open ball in the interior has positive volume, so it meets the slopes attained on $V$.
2. [Restricted conjugacy](P21481/CarrierConjugate.lean). For a slope $p$ attained on $V$, one has $\langle y,p\rangle-H(y)\le G(p)$ for all $y$. Continuity of the finite convex function $G$ extends this to $\overline D$.
3. [Translation](P21481/CarrierTranslation.lean). If a translate $p+v$ of a point of $D$ by $v\in V$ lay outside $\overline D$, a separating direction $w$ would give a linear upper bound on $H(tw)$. Combining with the linear bound on the opposite short component gives a linear bound in a nonzero long direction, contradicting finiteness of $G$.
4. [Combine two slopes](P21481/CarrierSuperadditive.lean). Take $q\in\partial H(x)$ and $p\in\partial H(z)$. The slope candidate $r=p+P_V(q-p)$ lies in $\overline D$. Its long component gives $G(r)=\langle x,r\rangle-H(x)$, and its short component gives $\langle z,r\rangle\ge H(z)$. Step 2 at $y=x+z$ proves the lower bound.

This argument avoids differentiating the conjugate along fibers. The next step derives the measure input for locally uniform limits from the exact equation.

## Mass on the long plane

Suppose $\mathrm{MA}_U=D\mathcal U$ and $k=\dim V\ge 2$. For every locally uniform limit $H$ along a sequence of positive heights tending to infinity, the [measure identity](P21481/CylinderLimitMass.lean) is

$$
\mathrm{MA}_H=D(P_V)_\ast\mathcal U.
$$

1. **Before passing to the limit.** Put $r=t^{1/(k+1)}$ and $F=V^\perp$. The [spatial transformation](P21481/CylinderCoordinates.lean) multiplies the long component by $t/r$ and the short component by $t$. The paired slope transformation has determinant $r^k=t/r$. This cancels the radial dilation factor. The [exact scaled measure](P21481/CylinderScaleMass.lean) is therefore the pushforward of $D\mathcal U$ by $P_V+r^{-1}P_F$.
2. **Convergence on tests.** The norm of the transformed point dominates the norm of its long projection. Hence the preimages of a fixed test support lie in one cylinder of finite radial mass for $k\ge 2$. [Dominated convergence](P21481/CylinderTestLimit.lean) gives the test limit. The [local finiteness proof](P21481/CylinderMeasureLimit.lean) uses the same cylinder estimate.
3. **Identification.** [Weak continuity](#alexandrov-weak-continuity) and uniqueness on compactly supported tests identify the limiting measure. For $D>0$ it has positive total mass and vanishes off $V$. [Splitting for the exact equation](P21481/CylinderExactSplit.lean) thus needs no separate concentration hypothesis.

The mass identity determines the coefficient once the long-direction power law is available.

## The two-scale coefficient

Use Euclidean volume and the probability measure on the unit sphere. Let $k=\dim V\ge 2$, let $\omega_k$ denote the volume of the unit ball in $V$, and let $J$ be the compact convex base in $F=V^\perp$. Suppose a locally uniform subsequential limit satisfies $H(x)=c\lVert x\rVert^{1+1/k}$ on $V$ for some $c>0$.

**Compute one mass in two ways.** Take the punctured unit ball in $V$, viewed as a subset of the ambient space.

* By the projected equation, its mass is $D m_{d,k}$. The [removed point has zero mass](P21481/ProjectedPuncturedMass.lean). [Polar integration](P21481/ProjectedBallMoment.lean) gives $m_{d,k}=\int\lVert P_V\theta\rVert^{-1} d\sigma(\theta)$, since a ray stays in the projected unit ball for that length. The kernel directions have zero spherical measure.
* By [additive splitting](P21481/CylinderExactSplit.lean), the [slope image factors](P21481/SplitSlopeImage.lean). Its short factor is [exactly $J$](P21481/BaseSupportSlopes.lean). The [long factor](P21481/PowerSlopeMass.lean) has volume $\omega_k(c(1+1/k))^k$. The [orthogonal product](P21481/OrthogonalRectangleVolume.lean) preserves Euclidean volume, so there is no additional Haar normalization constant.

[Equating the masses](P21481/CylinderCoefficient.lean) gives

$$
c=\frac{1}{1+1/k}\left(\frac{D m_{d,k}}{\omega_k |J|_{d-k}}\right)^{1/k}.
$$

**From subsequences to convergence.** [Uniqueness](P21481/CylinderLimitUnique.lean) now identifies every such limit with the same explicit function. The [convergence reduction](P21481/CylinderLimitOfProfiles.lean) passes from subsequences to all positive real heights tending to infinity. Its remaining subsequence hypothesis requires that every such sequence admit a locally uniformly convergent subsequence whose limit restricts to a positive power profile on $V$. The coefficient in that hypothesis is allowed to depend on the subsequence.

## Compactness from the long plane

**What needs to be checked on a sequence of heights?** Given any $t_i\to\infty$ with $t_i>0$, find one subsequence and one constant $c>0$ such that, along this subsequence,

$$
\frac{u(t_i^{k/(k+1)}x)}{t_i}\longrightarrow c\lVert x\rVert^{1+1/k}\qquad(x\in V).
$$

The subsequence must work simultaneously for every $x\in V$. The constant may initially depend on the subsequence. Here is why the [reduction](P21481/CylinderLongProfiles.lean) only asks for pointwise convergence on this plane.

1. For $x\in V$ and $z\in V^\perp$, adding $t_i z$ inside $u$ increases the quotient by at most the support function of $J$ at $z$. This gives a [pointwise upper bound](P21481/CylinderPointwiseBound.lean) on the whole space.
2. The supremum of these nonnegative convex functions is finite and convex, hence [bounded on compact sets](P21481/ConvexFamilyBound.lean). Interior slope estimates and [Arzelà–Ascoli](P21481/ConvexFamilySubsequence.lean) give a [locally uniformly convergent subsequence](P21481/CylinderSubsequence.lean).
3. Uniqueness of pointwise limits preserves the long profile on this further subsequence. The [mass calculation](#the-two-scale-coefficient) now fixes the same coefficient for every limit.

The [conjugacy argument](#two-scales-from-round-sections) supplies this law in the split branch.

## Compactness for split solutions

Assume the normalized measure bounds with error $1/2$, John frames for the sections $K_t$, and axis splitting with $k\ge 2$. Write $a(t)=\mathrm{diam} K_t$ and let $D_t$ be the absolute determinant of the frame map. We prove

```math
b\,a(t)^k\le D_t\le A\,t/a(t)
```

for all sufficiently large $t$, with $b,A>0$ independent of height.

* **Lower bound.** The first $k$ axes each have length at least $c a(t)$. Nesting with $K_1$ bounds each remaining length away from zero. [Multiply the axis lengths.](P21481/SplitVolumeLower.lean)
* **Upper bound.** Rotate the input of the normalized adjoint to align the long directions with a fixed plane. The preimage of the unit ball lies in the cylinder over that plane’s unit ball. Its radial mass is finite for $k\ge 2$. This [uniform angular moment estimate](P21481/LongMomentUpper.lean) and the normalized mass comparison give the [diameter estimate](P21481/SplitDiameterPowerUpper.lean).

For a slope $y$ at $z$, put $r=\lVert z\rVert\lVert y\rVert$. Then $u(z)\le r$ and $0,y\in K_r$. For large $r$ we obtain $r^k\le C\lVert z\rVert^{k+1}$. At $z=t^{k/(k+1)}x$ this [bounds the quotient](P21481/PowerDiameterBound.lean) by a constant depending on $x$. Bounded $r$ is immediate as $t\to\infty$.

Thus [every sequence of heights tending to infinity has a locally uniformly convergent two-scale subsequence](P21481/SplitCylinderCompactness.lean). This argument needs no power profile assumption. The next two sections identify the limit for the exact equation.

## Round sections at infinity

For the exact normalized equation, take a split solution with $k\ge 2$ and limiting long plane $V$. Write $a(t)=\mathrm{diam} K_t$. The [section limit theorem](P21481/SplitChartLimit.lean) proves the first displayed limit in the paper’s subsection *The limiting profile*.

```math
a(t)^{-1} K_{tv}\longrightarrow
\left\{y\in V:\lVert y\rVert\le \tfrac12 v^{1/(k+1)}\right\}.
```

The statement covers every sequence of positive heights tending to infinity. Convergence is in the Hausdorff metric, locally uniform for $v>0$.

1. **Why exactly $k$ dimensions?** Allow a different rotation at each height. A [lower-dimensional limit](P21481/SplitLateRankLower.lean) would force one of the first $k$ axes to become arbitrarily small relative to the longest. In the other direction, the ratio of the next axis to the longest tends to zero, so [every limit lies in a plane of dimension at most $k$](P21481/SplitLateRankUpper.lean).
2. **Why a ball?** Every member of this family now has minimal dimension. [Apply the projected equation and the least-dimension power laws](P21481/SplitLateRound.lean). The literature inputs are explicit parameters for Alexandrov expansion, the scalar Brascamp–Lieb inequality and open-set Brunn–Minkowski.
3. **Why the same plane?** In the original coordinates, [convergence of the orthogonal projections](P21481/SplitChartPlane.lean) identifies the span with $V$. The radius at $v=1$ is fixed by the unit diameter. Compactness and uniqueness then give convergence of the whole sequence.

We now pass from the limiting sections to the potential.

## Two scales from round sections

[Theorem in Lean](P21481/CylinderCorollary.lean) · [Long profile](P21481/SplitLongProfiles.lean) · [Exact coefficient](#the-two-scale-coefficient)

**Scope.** Start with the exact equation with density $D>0$ for Euclidean volume. Normalize by dividing the potential by $D^{1/d}$. Suppose the normalized sections have John frames satisfying [axis splitting](P21481/IterateSplitting.lean) with $2\le k<d$. The theorem produces the limiting long plane $V$, the compact convex body $J$ with nonempty interior in $V^\perp$, the identity $\overline{\mathrm{dom} U^*}=V+J$, and the locally uniform limit

```math
\frac{U(t^{k/(k+1)}x+tz)}t\longrightarrow
\frac{1}{1+1/k}\left(\frac{D m_{d,k}}{\omega_k\,\mathrm{vol}_{d-k}(J)}\right)^{1/k}
\lVert x\rVert^{1+1/k}+h_J(z).
```

Here $x\in V$ and $z\in V^\perp$. Lean uses the ambient coordinate $x+z$ via [orthogonal projection](P21481/CylinderPotential.lean). The proof uses the literature inputs for [round sections](#round-sections-at-infinity) and Alexandrov weak continuity. The [classification argument](#the-liouville-branch-and-the-cylinder) below identifies the plane intrinsically.

**Passing through the supremum.** Work first with the normalized potential $u$. Along a subsequence take a two-scale limit $H$ and a [limit](P21481/DiameterScaleSubseq.lean) $q$ of $a(t)t^{k/(k+1)}/t$. For each $x\in V$, [convex conjugacy](P21481/ChartConjugateLimit.lean) and the [support of a ball](P21481/PlaneBallGain.lean) give

```math
H(x)=\sup_{v>0}\left\{\tfrac12 q\,v^{1/(k+1)}\lVert x\rVert-v\right\}.
```

The lower bound uses [each fixed section](P21481/ChartSupportBounds.lean). For the upper bound choose a slope $y$ at $w=t^{k/(k+1)}x$. Its [contact height](P21481/SlopeContactHeight.lean) satisfies $0\le \langle y,w\rangle-u(w)\le u(2w)$. After division by $t$ these heights stay bounded. Take a convergent subsequence and test any fixed height just above its limit. This also covers a limiting contact height of zero.

[Optimization](P21481/RoundGainPower.lean) gives a common power coefficient for every $x$. If the trace vanished, every slope based on $V$ would lie in $V^\perp$, contradicting [positive projected mass](P21481/ProjectedTracePositive.lean). Thus the [coefficient is positive](P21481/RoundChartTrace.lean). Finally [restore the density](P21481/ScaledDualCylinder.lean) and apply [uniqueness of the two-scale limit](P21481/TwoScalesAtInfinity.lean).

## The Liouville branch and the cylinder

**What has been proved?** The [corollary](P21481/CylinderOfLiouville.lean) uses exactly the given plane $V$ and dimension $k\ge 2$ of the nonradial Liouville branch. For the exact equation it needs three conclusions of that branch. These are the two-sided power growth of the sphere maximum $M(R)$, the locally uniform profile after division by $M(R)$, and the closed slope image $V+J$ with compact convex base of nonempty interior. The only additional literature input is Alexandrov weak continuity. This implication counts as the corollary. The [classification](P21481/Liouville.lean) supplies these conclusions.

Put $p=1+1/k$ and $R=t^{1/p}$. The ratio $M(R)/t$ stays in a compact subinterval of the positive reals. On a [single subsequence](P21481/ProfileLongSubsequence.lean) it converges to a positive constant, so the given normalized profile supplies the long trace for all $x\in V$. The [closed dual domain equals the closed slope image](P21481/ExactDualClosure.lean). Projection recovers $J$ exactly. The [mass calculation](#the-two-scale-coefficient) now identifies every subsequential coefficient.

**Independent derivation from splitting.** The [exact split theorem](P21481/ExactSplitGrowthProfile.lean) uses the [conjugacy proof](P21481/CylinderCorollary.lean) of the two-scale formula. It uses neither the Liouville theorem nor the implication above. In the two-scale limit take $t=R^p$ and transverse argument $R^{-1/k}P_{V^\perp}x$. [Joint convergence](P21481/IsotropicOfCylinder.lean) gives, locally uniformly,

$$
U(Rx)/R^p\longrightarrow c\lVert P_V x\rVert^p .
$$

The [coefficient](P21481/CylinderConstant.lean) is positive. The limit attains its maximum $c$ on the unit sphere in $V$. [Uniform convergence on the sphere](P21481/SphereMaximumLimit.lean) gives $M(R)/R^p\to c$, hence the [logarithmic growth exponent](P21481/GrowthOfPowerLimit.lean) is $p$ and the [normalized profile](P21481/NormalizeSphereProfile.lean) follows.

**Why is the plane unique?** Every line parallel to $V$ in one cylinder has bounded projection to the short space of any second representation. Its direction therefore belongs to the second long plane. [Apply both inclusions](P21481/CylinderPlaneUnique.lean) to obtain equality, and hence equality of the dimensions.

## Selecting the fast block

**What survives the limit?** Suppose the level-one crossings on two unit axes occur at $r_i$ and $2r_i$, with $r_i$ bounded. For a locally uniform convex limit $U$ with $U(0)=0$, [pass to a subsequence](P21481/NonradialAxialLimit.lean) with $r_i\to a$. The first crossing forces $a>0$. Convexity gives

$$
U(ag)\le \tfrac12 U(2ag)=\tfrac12 < 1=U(ae).
$$

Thus the limit is nonradial. [Block symmetry and axial order](P21481/AxialCrossingLimit.lean) also pass to the limit, even if each comparison holds only eventually.

**Which plane occurs?** Suppose a normalized profile has the form $\lVert P_W y\rVert^p$ for a proper nonzero plane $W$ and $p>0$. On a sphere its maximum is attained precisely in $W$. By symmetry a maximizing vector remains maximizing when its second component changes sign. Subtraction puts that component in $W$. If it were nonzero, symmetry would put the entire second block in $W$, and axial order would put the first block there too. Hence [the maximizing plane](P21481/OrderedProjectionPlane.lean) is exactly the first block $V$.

**How does this yield global bounds?** For $k\ge 2$, [the estimate](P21481/OrderedFastGrowth.lean) uses the growth, profile and slope cylinder of the classification branch for the exact equation with $D=1$. The [power estimate on the first block](P21481/LongPowerComparison.lean) and [bounded transverse slopes](P21481/ShortLipschitz.lean) give the upper bound. For the lower bound, [evenness and an interior ball in the dual domain](P21481/EvenLinearLower.lean) control the linear term, and the transverse slope bound then controls $U(x,0)$ by $1+U(x,z)$. The [combined estimate](P21481/FastBoxEstimate.lean) holds on the whole space.

The [construction](#continuity-and-the-entire-solution) gives the ordered entire solution. The [realization proof](P21481/RealizeFast.lean) identifies its profile.

## Compactness on expanding domains

Suppose the level-one sections contain a common ball of radius $a>0$. Write $b>1$ for the reciprocal of the contraction factor. If dilation by $b$ carries the half-height section into the full-height section up to height $H_i$, [induction](P21481/DyadicSectionBall.lean) gives

$$
B(0,ab^j)\subseteq S_{2^j}(u_i)\qquad (2^j\le H_i).
$$

For any fixed ball, choose $j$ first. Since $H_i\to\infty$, the [same upper bound](P21481/ContractingSectionsSubsequence.lean) works there for all sufficiently large indices.

[Interior slope bounds](P21481/InteriorUnitDifference.lean) give equicontinuity on smaller balls. For the finitely many earlier indices, only continuity of the extensions is needed. [Arzelà–Ascoli](P21481/ExpandingConvexSubsequence.lean) supplies one locally uniformly convergent subsequence. The functions need to be convex only on their original domains.

[The resulting limit](P21481/OrderedExhaustionLimit.lean) is convex, nonnegative and normalized at zero. Given block symmetry, axial order and bounded level-one crossings in ratio two, it retains these properties and is nonradial. This step establishes compactness conditional on the section estimates. The next argument identifies the limiting Monge–Ampère measure.

## Passing the equation to the limit

**Literature input.** We use the [fixed-measure case on one open ball](P21481/BallAlexandrovStability.lean) of [Alexandrov weak continuity](#alexandrov-weak-continuity). If a sequence of convex functions on the ball has the same Alexandrov measure there and converges locally uniformly there to a convex function, the limit has that measure there. This local form is an explicit Phase 1 hypothesis. The whole-space formulation used for cylinders requires global convexity of every approximant.

**Why does it apply?** Extend each potential by its [constant boundary value](P21481/ConstantBoundaryExtension.lean) to obtain a continuous function. Fix an open ball centered at zero. All sufficiently late domains contain the ball. At its interior points [restriction preserves the set of supporting slopes](P21481/Restriction.lean). Apply stability to this tail on the ball. The extension outside the original domain plays no role in computing slopes.

**From balls to the whole space.** Intersect a Borel set with the increasing balls of radii $1,2,\ldots$. The slope images increase to the full slope image. [Continuity from below](P21481/MassFromOpenBalls.lean) on both sides yields the [global equation](P21481/MassOnExpandingDomains.lean), even for sets of infinite mass.

[The combined theorem](P21481/EntireOfOrderedDomains.lean) produces a nonradial entire solution with $D=1$ and the given block order from the stated finite-domain data. The [tuning argument](#continuity-and-the-entire-solution) now supplies these data.

## Solving on a centered domain

Let $S$ be a bounded open convex set containing zero and invariant under $x\mapsto -x$. The [normalized Dirichlet theorem](P21481/CenteredRadialDirichlet.lean) gives a convex solution of the exact equation with $D=1$, minimum zero at the origin and constant boundary value $H$. It is invariant under every linear isometry preserving $S$.

**Why is the singular measure admissible?** The [Dirichlet input](P21481/ZeroBoundaryConvex.lean) takes the Alexandrov measure of a convex function on a neighborhood of the closed domain. Use the [convex radial model](P21481/RadialModelConvex.lean) on the whole space. Its [Jacobian calculation](P21481/ModelRadialMass.lean) applies away from zero. If $p$ is a supporting slope at zero, evaluate its inequality at $tp$ and divide by $t>0$. Homogeneity gives

$$
\lVert p\rVert^2\le t^{1/d}U_{\rm rad}(p).
$$

Letting $t$ decrease to zero [forces $p=0$](P21481/RadialModelOrigin.lean). The singleton has zero volume and the prescribed measure also has no atom at zero. Hence the [measure identity holds on every Borel set](P21481/RadialDirichlet.lean).

**How is the solution normalized?** For any orthogonal symmetry $R$ of $S$, the [change of coordinates](P21481/RotatedRadialEquation.lean) preserves the equation. Zero-boundary comparison in both directions gives [equality of the solutions](P21481/RadialDirichletSymmetry.lean). In particular the solution $v$ is even, so convexity gives $v(0)\le v(x)$. [Comparison with zero](P21481/ZeroDirichletNonpos.lean) gives $v(x)\le 0$. Subtracting $v(0)$ preserves all supporting slopes and gives $H=-v(0)$.

For unequal ellipsoid radii, exchanging one axis from each block generally changes the domain. The [comparison below](#axial-order-on-ellipsoids) handles this change of domain.

## Axial order on ellipsoids

Let $V$ be the first block and $P$ its orthogonal projection. For $0<R\le L$ the [ellipsoid](P21481/BlockEllipsoid.lean) has equation

$$
\lVert y\rVert^2 + ((L/R)^2-1)\lVert Py\rVert^2 < L^2.
$$

[The axial inequality](P21481/EllipsoidDirichletOrder.lean) holds for the normalized solution. For unit vectors $e\in V$ and $f\in V^\perp$,

$$
u(rf)\le u(re)\qquad (0\le r\le R).
$$

**Comparison on a common open region.** Suppose two solutions agree in measure there and $W\le V_0$ on its boundary. If $W>V_0$ somewhere inside, [steepen and shift](P21481/StrictGapRegion.lean) $W$ to $cW+b$ with $c>1$ so the strict inequality persists somewhere but its region has closure inside the domain. [Slope inclusion](P21481/ShearComparison.lean) bounds the new slope volume by that of $V_0$. Yet the volume has [increased by a factor](P21481/RadialNoExpandedSlopes.lean) $c^d$ from a finite positive value. This proves [comparison](P21481/RadialDomainComparison.lean) even when the original domains differ.

**A stronger order on spheres.** Write $q(y)=\lVert Py\rVert$. For an orthogonal reflection $T$ compare $u(Ty)$ with $u(y)$ on the part of the ellipsoid where $q(Ty)<q(y)$. The defining inequality puts $Ty$ inside the ellipsoid. On the outer boundary the constant boundary height bounds $u(Ty)$. Where the projected lengths agree, [reflections within the blocks](P21481/ReflectInBlock.lean) and symmetry give equality. [Apply comparison](P21481/RadialOrderOnSpheres.lean) and choose a reflection carrying either point of a sphere to the other. This proves [monotonicity in projected length](P21481/BlockProjectionOrder.lean) at fixed radius. The axial endpoints follow by continuity from inside.

## The section volume product

For the normalized even solution with boundary height $H$, let $K_h$ be the closed section at height $h$ and $S$ its strict sublevel in the open domain. The [product theorem](P21481/FastSectionProduct.lean) gives explicit constants for

```math
c_d h^d\le |K_h|\,\mathcal U(K_h)\le C_d h^d,\qquad 0<h\le H.
```

**Which points contribute?** [Convexity along rays](P21481/StrictSectionClosure.lean) gives $\overline S=K_h$, including at $h=H$. The boundary of $S$ has zero volume and zero singular mass. We apply the equation only on $S$ and its half-dilate, so no boundary subgradient measure enters.

**Why do the two volumes cancel?** By [symmetry and John’s theorem](P21481/SymmetricJohn.lean), choose $L$ with $LB_1\subseteq K_h\subseteq LB_{2d}$ for closed balls $B_r$. Pair it with $T=hL^{-\mathsf T}$. An [interior tilted minimum](P21481/InteriorTiltSlopes.lean) and a [secant from a point of the half-section](P21481/HalfSectionSecant.lean) give the [two bounds](P21481/PairedSectionSlopes.lean)

$$
TB_{1/(4d)}\subseteq\partial u(S),\qquad
\partial u(\tfrac12 S)\subseteq TB_2.
$$

The [determinant product and radial scaling](P21481/PairedSetVolume.lean) give $|\det L| |\det T|=h^d$ and $\mathcal U(\tfrac12 S)=\mathcal U(S)/2$. [Multiplication](P21481/SymmetricSectionProduct.lean) gives the lower constant $|B_1| |B_{1/(4d)}|$ and the upper constant $2|B_{2d}| |B_2|$.

## Uniform section contraction

For the same class of even solutions, [one factor](P21481/UniformFastContraction.lean) $b>1$ works simultaneously for every domain and every height $0<h\le H$.
If $u(e)\le h/2$, then $be$ lies inside the domain and $u(be)<h$. This gives the contraction factor $1/b$.

**How is the factor chosen?** Let $S$ be the strict section at height $h$ and put $A=h-u(e)\ge h/2$. Choose an integer $N>2\cdot32^d$ and take $b=1+1/(2N)$. If $be$ lies outside $S$, [separation](P21481/PackingDirection.lean) gives a direction $v$ satisfying

$$
\langle v,-2e\rangle=A,\qquad -N\langle v,z-e\rangle\le A/4\quad(z\in S).
$$

The [interior tilt argument](P21481/DepthTiltSlopes.lean) puts the slopes with $\langle p,z-e\rangle\le A/2$ for all $z\in S$ inside the slope image of $S$. Within this set, the [packing lemma](P21481/PatchPacking.lean) fits $N$ disjoint translates of a smaller set of slopes.

**Where does symmetry enter?** Take the second point of the [inner copy](P21481/InnerCopy.lean) to be $-e$. The inner copy is then exactly $\tfrac12 S$. Its slope image scaled by $1/32$ fits in each translated set after the same translation. Since $\mathcal U(\tfrac12 S)=\mathcal U(S)/2$, [comparing volumes](P21481/SymmetricDepthPacking.lean) gives $N/32^d\le 2$, a contradiction. The [application to sublevels](P21481/FastSectionExpansion.lean) uses only the interior equation, including when $h=H$.

## Uniform bounds at level one

For a [normalized domain](P21481/FastDomain.lean) of boundary height greater than one, each unit ray has a [unique crossing](P21481/UnitCrossing.lean) of level one. Existence follows by continuity after extending by the boundary value. For uniqueness, if the value at radius $t$ is at most one, convexity from the origin bounds the value at $0\le s<t$ by $s/t<1$.

Let $r$ and $s$ be the crossings on the first and second blocks respectively. On a sphere, the first block maximizes the projection length and the second minimizes it. The [geometric bounds](P21481/CrossingBallBounds.lean) therefore give

$$
\overline B_r\subseteq K_1\subseteq\overline B_s .
$$

Since $\mathcal U(B_t)=t$, comparing the [volume product](#the-section-volume-product) with the two balls gives [constants](P21481/RadialProductBallBounds.lean) $a,B>0$ independent of the domain with $a\le s$ and $r\le B$. Already $s\le 2r$ gives $a/2\le r$, hence a [common inner ball](P21481/UniformCrossingBounds.lean).

**Finite-domain reduction.** For any prescribed height threshold, it suffices to find a solution above that threshold with $s=2r$. [The exhaustion theorem](P21481/EntireOfTunedSections.lean) then gives a nonradial entire solution of the exact equation with that same ratio and block order. It derives the uniform bounds and contraction internally and uses the fixed-ball stability input for the measure passage.

## Bracketing the axial ratio

Write $R\le L$ for the two radii of the domain and $r,s$ for the level-one crossings. We take $R\ge 1$.

**Making the height large.** The ellipsoid contains the unit ball, whose singular mass is one. A [bound on the boundary height](P21481/FastHeightBound.lean) would therefore bound the volume by the section product estimate. But when $L\ge 2N$, convexity puts [at least $N$ disjoint balls of radius one half](P21481/EllipsoidLongPacking.lean) along the second axis. Thus [the height grows without bound](P21481/LongEllipsoidHeight.lean), uniformly for $1\le R\le L$. Choosing $R$ large first keeps the height above a prescribed threshold throughout the family.

**The two endpoints.** At $L=R$, comparison on the ball gives [equal crossings](P21481/RoundCrossingsEqual.lean). For fixed $R$ and large $L$, suppose $s\le 2r$. The uniform bounds give $r\ge a/2$. [Iterating expansion](P21481/IteratedLevelExpansion.lean) gives $b^jr<R$ whenever $2^j\le H$. Choose $j$ with $b^ja/2>R$ and then $L$ large enough. This contradiction proves [the strict reverse inequality](P21481/LongEllipsoidRatio.lean) $s>2r$.

**The continuity step.** [The intermediate value argument](P21481/TuneByCrossingContinuity.lean) uses the difference $s-2r$. The next argument proves the required continuity of the crossings as functions of $L$.

## Continuity and the entire solution

Fix the first radius $R$ and vary the second radius $L\ge R$. Let $v_L=u_L-H_L$ denote the solution with zero boundary values. The [pullback](P21481/PullRadiusMass.lean)

$$
v(x)\longmapsto t^{-1-1/d}v(tx)
$$

preserves the exact equation. Indeed the slopes scale by $t^{-1/d}$, which cancels the factor $t$ from the singular mass. It also [preserves the zero boundary condition](P21481/PullRadiusBoundary.lean).

For a nearby radius $K$, take $a=\min(1,L/K)$ and $b=\min(1,K/L)$. The [domain inclusions](P21481/BlockEllipsoidScale.lean) and comparison give [two bounds](P21481/EllipsoidSolutionSandwich.lean) at any fixed interior point $x$ once $K$ is close enough to $L$,

$$
a^{-1-1/d}v_L(ax)\le v_K(x)\le b^{1+1/d}v_L(x/b).
$$

Both sides [converge](P21481/EllipsoidUnshiftLimit.lean) to $v_L(x)$. Subtract the value at zero. On a unit ray, choose interior points just below and above the unique level-one crossing. Their strict inequalities persist, so [the crossing varies continuously](P21481/CrossingContinuousOfValues.lean).

**What is now proved?** [OrderedEntireSolution](P21481/OrderedEntireSolution.lean) combines this continuity with the endpoint estimates, intermediate value theorem and exhaustion. Given a unit direction in each of the two orthogonal blocks, it produces a nonradial entire solution for $D=1$ with block symmetry, axial order and level-one crossings in ratio two. The explicit literature inputs are Dirichlet existence, zero-boundary comparison and fixed-ball stability. Identification of its asymptotic profile remains a separate step.

## From nonradiality to splitting

For the normalized exact equation in dimension at least two, [exact_nonradial_split](P21481/ExactNonradialSplit.lean) applies to the solution [constructed by exhaustion](P21481/OrderedEntireSolution.lean#L41). If splitting failed, the [splitting theorem](P21481/AxisSplitting.lean) at zero error would rule out every positive power loss in section volume. [Rigidity without loss](P21481/RadialOfNoLoss.lean) would then force the radial model. This uses the same Alexandrov expansion, scalar Brascamp–Lieb and open-set Brunn–Minkowski inputs on the relevant subspaces. The argument does not determine the dimension of the long plane.

## Identifying the fast plane

Why does the plane selected by splitting coincide with the prescribed block? Write $d(t)$ for the diameter of the height-$t$ section of the conjugate. At spatial scale $t/d(t)$, the [small-ball bound](P21481/ChartSmallBound.lean) controls the potential divided by $t$. The [round section limit](P21481/SplitChartLimit.lean) includes rank one by [one-dimensional rigidity](P21481/RankOneExact.lean). The support function of the limiting ball depends on the [projected norm](P21481/ProjectedBallGain.lean). Conjugation gives a [local profile](P21481/ChartLocalProfile.lean) proportional to $|P_W x|^{1+1/k}$ on the half-unit ball.

Scale any two test vectors into that ball. Their [axial order and symmetries](P21481/OrderedLocalPlane.lean) pass to the profile, forcing [the limiting plane to equal the prescribed block](P21481/OrderedSplitPlane.lean). For $k\ge2$, [realize_fast_higher](P21481/RealizeFastHigher.lean) combines exhaustion and splitting with the cylindrical profile to give local uniform convergence after spherical normalization and the global two-sided estimate. The proof uses the previously listed inputs for exhaustion, splitting and Alexandrov weak continuity.

## Spherical normalization

The [profile theorem for a split exact solution](P21481/ExactSplitSphereProfile.lean) applies also when the limiting plane is a line. No estimate comparing the spherical maximum to a pure square is needed.

1. Given radii tending to infinity, [choose heights](P21481/ChartScaleSequence.lean) so that height divided by dual diameter equals the desired radius times a fixed enlargement factor. Continuity gives the heights. The section bound on arbitrarily large test balls shows that this ratio is unbounded.
2. The enlargement puts the test point and the unit sphere inside the half-unit ball. A [uniform Lipschitz estimate](P21481/ChartInnerDist.lean) there extends the local chart limit to [moving points](P21481/ChartMovingLimit.lean).
3. Take a subsequence of [maximizing directions](P21481/ScaledSphereMaximizer.lean) converging on the unit sphere. The projected norm is at most one and equals one at a fixed unit vector in the long plane. These bounds [determine the limiting maximum](P21481/MovingMaxLimit.lean). Dividing cancels the unknown positive coefficient. The [joint limit](P21481/SphereProfileOfRoundCharts.lean) gives local uniform convergence.

[Realization](P21481/RealizeFast.lean) takes any nonzero proper subspace, in particular the coordinate block of the proposition. Both the profile and the additional two-sided bound for ranks at least two refer to the same solution. The literature inputs are those for exhaustion, splitting and the higher-rank cylinder argument. The proof does not assume the Liouville dichotomy.

## Growth with measure error

Suppose the normalized Monge–Ampère measure lies between half and three halves of the reference measure. Given axis splitting with $k\ge 2$, [pinched_split_growth](P21481/PinchedSplitGrowth.lean) proves the cylinder description of the closed slope image, two-sided growth of the spherical maximum with exponent $1+1/k$, and the corresponding logarithmic limit.

The [upper estimate](P21481/SphereUpperOfPowerDiameter.lean) chooses a height at which the radius times the dual diameter is at most the height. In the other direction, a bounded transverse projection gives [a volume bound](P21481/CylinderSectionVolume.lean) by a constant times the diameter to power $k$. Combining this with the diameter estimate and the half-ball mass bound gives the [lower estimate](P21481/SphereLowerOfCylinder.lean). The [logarithmic limit](P21481/LogGrowthOfBounds.lean) follows by squeezing. This proof uses no exact profile. The rank-one proof below uses a different diameter estimate.

## The rank-one diameter

Write $a(t)$ for the diameter of the dual section $K_t$. Its central transverse slice has [nondecreasing volume](P21481/SectionSliceMono.lean). The ratio at heights $2t$ and $t$ tends to one, so [dyadic iteration](P21481/SubpowerOfDoubling.lean) bounds this volume by $C_\delta t^\delta$ for every $\delta>0$. The [volume comparison](P21481/SplitSubpowerVolume.lean) gives $|K_t|\le C_\delta t^\delta a(t)^k$. In rank one this and the mass lower bound imply [the eventual estimate](P21481/RankOneDiameterLower.lean) $a(t)\ge t^{1/2-\delta}$.

For the upper estimate, the reference mass in a fixed-width slab inside a ball of radius $Bt$ is [at most logarithmic](P21481/ExpandingSlabMass.lean). The [axis ratio bound](P21481/FrameLinearEccentricity.lean) lets us apply this to [the angular integral](P21481/SlabMomentUpper.lean).

## The growth branch in all ranks

[Growth from splitting](P21481/GrowthOfAxisSplit.lean) starts from the normalized equation with relative error at most one half and a split of the dual sections. It gives the logarithmic growth exponent $1+1/k$. The [limiting plane](P21481/SplitPlaneAllFrames.lean) is the same for every admissible family of section frames. For $k\ge2$ one also gets the two-sided power bound and a cylinder with compact transverse base. In the exact case it gives the locally uniform spherical profile in every rank.

For $k=1$, the [diameter estimate](P21481/SplitDiameterLogUpper.lean) gives $a(t)^2\le Ct(1+\log t)$. The logarithm [costs less than any positive power](P21481/PowerUpperOfLog.lean). Combined with the lower estimate this puts the diameter between $t^{1/2-\delta}$ and $t^{1/2+\delta}$ for all large heights, for every $\delta>0$. Testing the section at heights $R^p$ gives [power bounds on the spherical maximum](P21481/SpherePowerWindow.lean) for exponents on either side of two. Hence the [logarithmic exponent is two](P21481/RankOneGrowth.lean). This leaves room for the logarithmic correction in the planar theorem.

## Choosing between the two alternatives

For the normalized equation, [normalized_alternatives](P21481/NormalizedAlternatives.lean) chooses both the error threshold and the stability constant before taking any solution. The preliminary linear estimate either holds for every nonzero point and every supporting slope, or a fixed power loss in volume gives splitting. This second case yields the growth branch above. All inputs from earlier work are the same as for preliminary rigidity and splitting.

[Mutual exclusion](P21481/RadialExcludesFast.lean) follows from the strict exponent gap. The radial estimate bounds the spherical maximum by a constant times $R^{1+1/d}$, whereas every proper fast plane gives a strictly larger logarithmic exponent.

## Growth and rigidity at positive density

[Liouville](P21481/Liouville.lean) chooses the threshold and constant before the density $D>0$, the error and the solution. [Normalization](P21481/NormalizeDensity.lean) divides the potential by $D^{1/d}$. On restoring the density, the [radial error](P21481/RestoreDensityBounds.lean) gains that same factor. The [fast branch](P21481/RescaleFastAlternative.lean) retains the limiting plane and exponent. For $k\ge2$ it also retains two-sided growth and the cylindrical description of the closed slope image.

At zero error [the radial estimate forces equality and the radial profile](P21481/RadialExactProfile.lean). Existence is a separate assertion. [The full-rank solution](P21481/ExactDensity.lean) uses the radial mass formula including the origin. [Every proper plane](P21481/RealizeFastDensity.lean) is realized for Euclidean volume by scaling the unit-density construction, with its weak continuity, stability, Dirichlet and comparison inputs.

## The planar boundary kernel

The Green identity in the planar argument compares two smoothing scales. The Lean [kernel](P21481/PlaneKernel.lean) takes squared width $a=s^2$ as its first argument. Thus $K(a,p)=a/(2(p^2+a)^{3/2})$ and the height variable enters through $a=4cy$.

| What the proof needs | Verified result |
|---|---|
| A probability density with controlled tails | [Mass one](P21481/PlaneKernelMass.lean), [first absolute moment](P21481/PlaneKernelMoment.lean) equal to $s$, and [mass outside radius $R$](P21481/PlaneKernelTail.lean) at most $s^2/R^2$ |
| A solution of the homogeneous equation | [Horizontal](P21481/PlaneKernelHorizontal.lean) and [vertical](P21481/PlaneKernelVertical.lean) derivatives give [the equation and height derivative bound](P21481/PlaneKernelPDE.lean) |
| Control of smoothing at width $r$ | The [mean value estimate](P21481/PlaneKernelConvolution.lean) and [derivative bound](P21481/PlaneKernelBound.lean) give [uniform error](P21481/PlaneKernelApproximation.lean) at most $3r/(2L^2)$ for a kernel of width $L$ |

## Bounds at the two edges of the Green strip

The [weighted convolution estimate](P21481/PlaneKernelWeighted.lean) gives the spatial decay missing from the uniform bound. For widths $0<r\le L$, the error is at most

```math
808\,\frac{Lr}{(L+|p|)^3}.
```

The proof splits translations at $(L+|p|)/2$. [Small translations](P21481/PlaneKernelNear.lean) use a local derivative bound. For [large translations](P21481/PlaneKernelFar.lean) one kernel is small while the other has mass one. [Integration](P21481/PlaneKernelIntegrate.lean) then uses the first absolute moment. The same argument works for the [logarithmic width derivative](P21481/PlaneKernelHeight.lean).

With $L=2\sqrt{cy}$, write $K=\Phi_P-\Phi_1$. The [differentiation under the integral](P21481/PlanePhi.lean) is justified using a [local majorant](P21481/PlaneKernelUniform.lean).

* At the [upper edge](P21481/PlanePhiUpper.lean), $L\ge P>1$. The common leading kernel cancels, giving $\lvert K\rvert+y\lvert K_y\rvert\le 2424 LP/(L+|p|)^3$.
* At the [lower edge](P21481/PlanePhiLower.lean), $L\le r$. Exchanging the two widths bounds $\lvert\Phi_r\rvert+y\lvert\partial_y\Phi_r\rvert$ by $1624r^2/(r+|p|)^3$.

## Why the spatial derivative gains one power

Write $f=\mathsf P_L$ and let $E(p)$ denote the derivative of $f*\mathsf P_r-f$ for $0<r\le L$. The [derivative estimate](P21481/PlaneKernelDerivativeError.lean) is

```math
|E(p)|\le 4848\,\frac{Lr}{(L+|p|)^4}.
```

The proof estimates the two summands of $(L+|p|)|E(p)|$ separately.

1. For [the width term](P21481/PlaneKernelWidthError.lean), apply the weighted estimate to $Lf'/2$. The [second derivative bound](P21481/PlaneKernelWidthSecond.lean) controls its derivative.
2. For the other term, write $p=(p-q)+q$ inside the integral. The first part uses [the estimate for $xf'(x)/2$](P21481/PlaneKernelLinearError.lean). For the second, [integrate by parts on the real line](P21481/PlaneKernelWeightedIBP.lean) with factors $f(p)-f(p-q)$ and $q\mathsf P_r(q)$. Its derivative in the second factor is the negative logarithmic width derivative, so [the translated difference](P21481/PlaneKernelDeltaWidth.lean) supplies the small factor $r$.

The [paired derivative](P21481/PlanePhiUpperDP.lean) therefore decays to fourth order at the upper edge. Differentiation under the integral in space ([once](P21481/PlaneKernelConvDP.lean), [twice](P21481/PlaneKernelConvDPP.lean)) and [in height](P21481/PlanePhiEquation.lean) also proves the homogeneous equation for the smoothed kernel. The next step is to pair this kernel with the averaged potential.

## Vanishing of the boundary terms

Let $H$ be the partial Legendre transform in the horizontal variable. With $B(p,y)=(H(p,y)+H(p,-y))/2-H(p,0)$ and $K=\Phi_P-\Phi_1$, define

```math
G(y)=\int_{\mathbb R}(K B_y-K_y B)(p,y)\,dp .
```

[Both limits of $G$ are zero](P21481/PlaneFluxLimits.lean). This step takes vertical differentiability, continuity of $H_y$ at zero, measurability of the horizontal slices and the [growth estimate](P21481/PlaneAverageBound.lean) for $H_y$ as hypotheses. It uses exponent $1/2$ in the growth estimate, with the height scaled by $2\sqrt c$.

* **At zero**, [averaging](P21481/PlaneAverage.lean) forces $B(p,0)=B_y(p,0)=0$ without a symmetry assumption. Consequently $B/y$ and $B_y$ tend to zero. [Dominated convergence](P21481/PlaneFluxZero.lean) uses the [integrable weight](P21481/PlaneWeight.lean) $(1+|p|)\mathsf P_1(p)$.
* **At infinity**, the upper-edge cancellation and the first moment give [an integral bound](P21481/PlaneFluxUpper.lean) proportional to $P/\sqrt L$ with $L=2\sqrt{cy}$. [This tends to zero](P21481/PlaneFluxInfty.lean).

[The fundamental theorem of calculus](P21481/PlaneFluxFTC.lean) then gives the desired cancellation once the derivative of $G$ has been identified and its integrability proved. Establishing these facts and deriving the input estimates from the original solution remain part of the planar argument.

## The Green identity on a strip

[Green cancellation under explicit inputs](P21481/PlaneGreenOfEquation.lean) uses the vertical equation $B_{yy}=-c Q_p$. In the paper, $Q$ is the average of the two inverse hyperbolic sine terms and $F=Q-B_p/y$. With $K=\Phi_P-\Phi_1$, the [divergence calculation](P21481/PlaneDivergence.lean) gives

```math
\partial_y(KB_y-K_yB)+c\,\partial_p(KQ-K_p B/y)=cK_p F .
```

The [homogeneous equation for the test function](P21481/PlaneTestPartials.lean) cancels the terms containing $B$ without differentiating $B_p$ a second time. This matters because the boundary trace in $B$ need not have a classical second derivative.

1. [Integrate on a rectangle](P21481/PlaneGreenBox.lean) by [Fubini and the fundamental theorem of calculus](P21481/PlaneRectangle.lean).
2. [Widen the rectangle](P21481/PlaneGreenStrip.lean) at fixed positive heights. The [side terms vanish](P21481/PlaneSideLimit.lean) by the [spatial bounds](P21481/PlaneTestLocal.lean) and at most quadratic growth of $Q$ on each strip. The [horizontal slices of the vertical flux are integrable](P21481/PlaneFluxIntegrable.lean).
3. [Pass to the two height limits](P21481/PlaneCloseStrip.lean) using the [vanishing boundary terms](P21481/PlaneFluxLimits.lean).

The next section derives the transformed equation and several of these hypotheses from properties of the original potential.

## The partial Legendre transform

Fix a height $y$. To exchange the horizontal position $x$ for the slope $p$, solve $U_x(x,y)=p$ and write $x=T(p,y)$. The [coordinate theorem](P21481/PlaneCoordinatesExist.lean) needs a continuous supporting gradient, strict midpoint convexity along horizontal lines and a lower growth estimate on the horizontal axis.

* **Existence.** [Compare opposite heights](P21481/PlaneHorizontalSurjective.lean) to transfer growth on the axis to each horizontal line. The slopes then bracket any prescribed $p$.
* **Uniqueness and continuity.** [Strict increase](P21481/PlaneHorizontalStrict.lean) gives uniqueness. [Trapping the inverse between nearby points](P21481/PlaneInverseContinuous.lean) gives joint continuity even at $y=0$.
* **Differentiation.** The [envelope identities](P21481/PlaneEnvelope.lean) for $H(p,y)=pT(p,y)-U(T(p,y),y)$ give $H_p=T$ and $H_y=-U_y(T,y)$. Away from the axis the [inverse derivatives](P21481/PlaneInverse.lean) and [Schur complement](P21481/PlaneSchur.lean) yield

```math
H_{yy}=-\frac{\det D^2 U}{U_{xx}}=-c\,\partial_p\mathrm{arsinh}\left(\frac{T}{|y|}\right).
```

[Averaging the equation](P21481/PlaneTransformedEquation.lean) at opposite heights gives the equation used in the [strip calculation](#the-green-identity-on-a-strip).

**Connection to the paper.** The [supremum formula](P21481/PlaneLegendreSup.lean) identifies $H$ with $\sup_x(px-U(x,y))$. At $U(0)=0$, the [vertical slope bound controls the vertical axis](P21481/PlaneAxisUpper.lean), so no separate estimate on that axis is needed.

The [normalized formulation](P21481/PlaneGreenNormalized.lean) separates integrability on compact rectangles from absolute integrability over the full half-plane. The next argument handles the first of these.

## Local integrability of the fluxes

Why can we integrate the divergence identity on a rectangle that stays above the axis? Write $V=K B_y-K_yB$ and $W=c(KQ-K_p B/y)$. We need both $V_y$ and $W_p$ to be integrable.

1. [Dominated convergence](P21481/PlaneJointConv.lean) gives [joint continuity of the kernel and its first two horizontal derivatives](P21481/PlaneRowJoint.lean) at positive heights.
2. [Continuity of the horizontal Hessian entry](P21481/PlaneAsinhJoint.lean) off the axis gives continuity of $Q_p$. The [averaged potential and its horizontal derivative](P21481/PlaneAverageJoint.lean) are continuous even across the axis.
3. Hence $W_p$ is continuous. The [divergence identity](P21481/PlaneFluxesJoint.lean) now gives $V_y=cK_p F-W_p$, also continuous. This avoids taking a second derivative of the boundary trace.

[Compactness gives both integrals](P21481/PlaneBoxRegularity.lean). The [resulting Green theorem](P21481/PlaneGreenClassical.lean) still requires the classical solution hypotheses and growth estimates above, and absolute integrability of $K_p F$ on the whole half-plane. Compactness gives no control as $y$ tends to zero or infinity.

## Approaching the singular axis

The difficulty at $y=0$ is the difference quotient $(T(p,y)-T(p,0))/y$ in the nonlinear flux $F$. Continuity alone gives no integrable rate. [Compare supporting slopes](P21481/PlaneSlopePair.lean) at $(T(p,\pm y),\pm y)$ and $(T(p\pm s,0),0)$ with $s=\sqrt y$.

For $0<s\le L$, bound $|T(q,0)|$ by $N$ for $|q|\le 2L$ and $|U_y(T(q,t),t)|$ by $M$ for $|q|\le 2L$, $|t|\le s^2$. The [pointwise comparison](P21481/PlaneSecantBound.lean) and [integration of the shifted trace](P21481/PlaneShiftFTC.lean) give

```math
\int_{-L}^L |T(p,\pm y)-T(p,0)|\,dp \le 4\sqrt y\,(N+LM).
```

The [Lipschitz estimate for inverse hyperbolic sine](P21481/PlaneNearError.lean) then yields the [integrated approximation](P21481/PlaneNearL1.lean)

```math
\int_{-L}^L |F(p,y)-\mathrm{arsinh}(T(p,0)/y)|\,dp
\le \frac{8(N+LM)}{\sqrt y}.
```

For fixed $L$, compactness supplies uniform $M,N$ up to height $L^2$. A [square root bound](P21481/PlaneArsinhRoot.lean) controls the remaining term. Since the [kernel derivative is uniformly bounded](P21481/PlanePhiUniformDP.lean), [absolute integrability of the paired source](P21481/PlaneSourceNear.lean) follows on $(0,L^2]\times[-L,L]$ in $(y,p)$ coordinates. The constants depend on $L$. The next section tracks this dependence. For the horizontal tails, we have [fourth-order decay](P21481/PlanePhiSmallDecay.lean) of the kernel derivative when $\sqrt{4cy}\le r$.

## Absolute convergence on the half-plane

[Green identity from the axial profile](P21481/PlaneGreenOfProfile.lean) proves both absolute convergence and cancellation. The two estimates that make the tail sum converge have different origins.

* **Growth of the solution.** Write $M(r)$ for the spherical maximum. If $\log M(r)/\log r\to 2$ and $U(\pm r,0)/M(r)\to 1$, the [axial lower estimate](P21481/PlaneAxisProfile.lean) of order $5/3$ gives [growth of the inverse trace](P21481/PlaneTraceGrowth.lean) of order $3/2$. Together with the [vertical bound](P21481/PlaneVerticalShell.lean), this controls the constants in the preceding argument.
* **Decay of the kernel.** When the smoothing scale exceeds both fixed widths, the leading terms of the two horizontal derivatives cancel. [Combining the small and large scales](P21481/PlaneRowDecay.lean) gives cubic decay in $1+\sqrt{4cy}+|p|$.

For $t=2^n$, [cover the half-plane](P21481/PlaneShell.lean) by the regions

$$
t^4/16 \le 1+\sqrt{y}+|p|\le t^4,\qquad y>0.
$$

On each region, the [integral of the absolute flux](P21481/PlaneBlockGrowth.lean) is at most $44Ct^{11}$, while the [kernel derivative](P21481/PlaneShellKernel.lean) is bounded by $D/t^{12}$. Thus the absolute integral of $K_p F$ is at most $44CD/t$. [Summing the geometric series](P21481/PlanePairIntegrable.lean) covers both tails.

The following argument recovers strict convexity and both axial limits from the original equation.

## From the entire solution to the Green identity

[Start with the planar equation](P21481/PlaneEntireGreen.lean) for a normalized entire convex potential. Its Monge–Ampère measure is exactly $D$ times the singular radial measure. Nonradiality is witnessed by two points of equal norm at which the values differ.

### Why is the potential strictly convex?

1. [At the origin](P21481/PlaneOriginRigidity.lean), the contact dimension inequality becomes $2\dim Z<1$ for the span of the zero set. Thus only the origin minimizes the potential. Local regularity makes the supporting slope there unique.
2. [Minimize on the unit circle](P21481/PlaneCoercive.lean) to obtain a positive linear lower bound up to an additive constant. This allows an unbounded contact set to be cut down to a cap with an exposed point.
3. If one slope touched at distinct points, the [cap argument](P21481/PlaneFiberUnique.lean) would produce an exposed point away from the origin. [Localization with constant weight](P21481/PlaneLocalization.lean) forces the entire contact set to be that one point. This proves [strict convexity and differentiability at zero](P21481/PlaneEntireStrict.lean).

### Which coordinates enter the calculation?

[The Liouville dichotomy](P21481/PlaneNonradialFast.lean) rules out the radial alternative. In dimension two the only possible fast rank is one. On its [limiting line](P21481/PlaneFastAxis.lean), both unit directions give normalized limit one. Choose a unit vector $e$ on that line and a unit vector $w$ on its orthogonal complement. In [these coordinates](P21481/PlaneChart.lean), the two gradient components give continuous supporting slopes once differentiability off zero is known.

The [combined theorem](P21481/PlaneEntireGreen.lean) uses the density constant $D/(2\mu(B_1))$, equal to $D/(2\pi)$ for ordinary planar area. It retains the explicit literature inputs of the Liouville theorem.

The transverse slope estimate in the coordinate hypotheses follows from the same rank-one splitting as the profile, as detailed below.

## Growth perpendicular to the limiting line

Let $V$ be the limiting line of the nonradial solution. For every positive integer $n$, [the growth theorem](P21481/PlaneEntireGrowth.lean) gives a constant $A_n$ such that

$$
|\langle p,w\rangle|^n \le A_n(1+\|x\|),\qquad
p\in\partial U(x),\quad w\in V^\perp,\quad \|w\|=1.
$$

The estimate holds for every supporting slope. To see why the direction matters, write $K_t$ for the height-$t$ sublevel set of the conjugate and fix $0<\delta<1/4$.

1. [Control the short axis](P21481/PlaneShortLength.lean). In dimension two the area factor is the product of the two principal lengths. Divide out the long length in the subpower volume bound to get $\ell_2(t)\le Ct^\delta$.
2. [Track the rotations](P21481/PlaneRotationRate.lean). The diameter is eventually between $t^{1/2-\delta}$ and $t^{1/2+\delta}$. Comparing heights $t$ and $2t$ and [summing along doublings](P21481/PlaneDyadicTail.lean) bounds the distance between the moving and limiting projections by $Ct^{2\delta-1/2}$.
3. [Project onto the fixed perpendicular](P21481/PlaneTransverseSection.lean). Multiplying the rotation error by the diameter and adding the short length bounds the transverse extent of $K_t$ by $Ct^{3\delta}$.
4. [Use a secant at twice the point](P21481/PlaneSlopeHeight.lean). The logarithmic growth exponent gives a coarse cubic bound on the necessary height. Choosing $\delta=1/(9n)$ proves the [slope estimate](P21481/PlaneTransverseSlope.lean).

[The normalized theorem](P21481/PlaneNormalizedGrowth.lean) uses the same line for the profile and the transverse estimate. [Rescaling](P21481/PlaneGrowthData.lean) restores arbitrary positive density. Taking $n=8$ supplies the growth input in the [Green reduction](P21481/PlaneGreenReduction.lean). The next two arguments supply the remaining regularity and coordinate equation.

## The equation away from zero

Write $B$ for the unit ball and $\mu$ for Haar measure. For the exact planar equation with density multiplier $D>0$, the [local mass formula](P21481/PlaneLocalMass.lean) identifies the density on every open ball. At any $z\ne 0$, a sufficiently small ball has a smooth density bounded above and below by positive constants.

For a strictly convex solution, [interior regularity](P21481/StrictInteriorTwo.lean) supplies $C^2$ regularity on that ball. This is the explicit literature input. The [Jacobian argument](P21481/HessianAbsDetOfDensity.lean) then gives the [pointwise formula](P21481/PlaneInteriorDet.lean)

```math
\left|\det D^2 U(z)\right|=\frac{D}{2\mu(B)\,\|z\|}.
```

The absolute value matters. Convexity recovers the sign and strict positivity in the longitudinal direction as follows.

## The planar Green identity

[Theorem plane_green](P21481/PlaneGreen.lean) starts with the exact nonradial equation and the [phase 1 literature hypotheses](GUIDE.md#what-is-assumed). It selects the limiting line and proves the identity for **every** choice of unit vectors along and perpendicular to that line, and for every $P>1$.

**From the density to the coordinate equation.** In the chosen orthonormal frame let $a=U_{xx}$, $b=U_{xy}$ and $d=U_{yy}$. Away from zero the [Hessian is symmetric and nonnegative](P21481/LocalHessian.lean). Its [determinant](P21481/PlaneFrameDet.lean) is $ad-b^2$. The density makes this nonzero, so [the quadratic form argument](P21481/PlaneFormSign.lean) gives both $a>0$ and $ad-b^2>0$. The [chain rule](P21481/PlaneGradientJet.lean) now yields the [classical equation](P21481/PlaneClassicalOfMass.lean) required for the partial Legendre transform.

**From the coordinate equation to cancellation.** Write $T=H_p$ for the inverse slope and average over the two signs with $y>0$ fixed.

$$
F(p,y)=\frac12\sum_{\sigma=\pm1}\left[
\mathrm{arsinh}\frac{T(p,\sigma y)}{y}
-\frac{T(p,\sigma y)-T(p,0)}{y}\right].
$$

The [kernel](P21481/PlaneKernel.lean) takes the square of the scale as its first argument. Thus [the convolution](P21481/PlanePhi.lean) uses $4cy$ and $P^2$. The [conclusion](P21481/PlaneChartGreen.lean) gives absolute integrability of the paired source and

```math
\int_0^\infty\!\int_{\mathbb R}\partial_p(\Phi_P-\Phi_1)\,F\,dp\,dy=0.
```

The [Green reduction](P21481/PlaneGreenReduction.lean) uses the same limiting line for the growth bounds and the integration argument.

## Where the logarithm enters

In the low part of the Green integral one wants to replace the nonlinear flux by $\mathrm{arsinh}(q/y)$ with $q=h'(p)$. For every real $q$ and $Y>0$, [the height integral](P21481/PlaneArsinhIntegral.lean) is absolutely convergent and equals

```math
\int_0^Y\mathrm{arsinh}(q/y)\,dy
=Y\mathrm{arsinh}(q/Y)+q\mathrm{arsinh}(Y/|q|).
```

At $q=0$ the value is zero. The [primitive](P21481/PlaneHeightPrimitive.lean) extends [continuously to height zero](P21481/PlaneHeightEndpoint.lean). Subtracting $q\log(Y/|q|)$ leaves an error bounded in absolute value by

* [$(1+\log 3)|q|$](P21481/PlaneHeightEstimate.lean) when $0<|q|\le Y$,
* [$(2+\log(|q|/Y))|q|$](P21481/PlaneHeightLarge.lean) when $|q|\ge Y$.

The following argument integrates these estimates against the kernel derivative.

## The low-height model

The goal is to extract a logarithm whose argument is independent of the horizontal coordinate. For a measurable function $q$ write

```math
A(P)=-\int_{\mathbb R}\mathsf P_P'(p)q(p)\,dp,\qquad B=P A(P),\qquad t=1+|p|/P.
```

Suppose $P>0$, $0<B\le Y$ and $|q(p)|/B\le C t^{3/2}$ with $C\ge1$. The [model estimate](P21481/PlaneLowModel.lean) proves absolute integrability and

```math
\left|-\int_0^Y\!\int_{\mathbb R}\mathsf P_P'(p)
\mathrm{arsinh}(q(p)/y)\,dp\,dy
-A(P)\log(Y/B)\right|
\le 96(1+C(C+8))A(P).
```

The bound has no extra logarithmic factor. Three steps explain why.

1. [Change the scale](P21481/PlaneLogShift.lean) inside the logarithm. For $z=|q|/B$ the error at fixed $p$ is at most $B(4z+z|\log z|)$, including the case $z=0$.
2. [Bound this expression](P21481/PlaneLogEnvelope.lean) by a constant times $Bt^2$. The [fourth-power decay of the kernel derivative](P21481/PlaneKernelEnvelope.lean) makes the result integrable with a bound proportional to $B/P$.
3. [Exchange the integrals](P21481/PlaneHeightFubini.lean). At fixed $p$ the sign of the integrand is constant in $y>0$, so the absolute height integral is the absolute value of the signed one.

For the application one still needs the normalized growth bound for $q=h'$, the transverse slope bound below, and the large-height estimates.

## Restoring the convolved kernel

In the low-height model, replace $\mathsf P_P'$ by $\partial_p\Phi_P$. Assume in addition that $c>0$ and $2\sqrt{cY}\le P$. The [convolved estimate](P21481/PlaneLowConvolved.lean) retains absolute integrability and the same leading term $A(P)\log(Y/(P A(P)))$. The [change in the integral](P21481/PlaneLowKernel.lean) has absolute value at most $38784 C A(P)$.

The [pointwise error](P21481/PlaneLowPoint.lean) is bounded by a product of $y^{-1/2}$ and $(P+|p|)\mathsf P_P(p)$, times $9696 C A(P)\sqrt{4c}/P^2$. The [two factors integrate](P21481/PlaneProductError.lean) to $2\sqrt Y$ and $2P$. This argument uses only the normalized slope bound and the restriction on $Y$. The next argument treats the nonlinear flux.

## The nonlinear flux below the splitting height

[The low-height theorem](P21481/PlaneNearFluxBalance.lean) uses the actual averaged flux $F$ and the convolved kernel of the Green identity. Write $H$ for the splitting height, $q(p)=T(p,0)$ and $A=A(P)$. The conclusion is absolute integrability and

```math
\left|-\int_0^H\!\int_{\mathbb R}\partial_p\Phi_P\, F\,dp\,dy
-A\log\frac{H}{PA}\right|
\le \big(96(1+C(C+8))+44939136C\big)A.
```

Here $c,P,A>0$, $C\ge1$, $PA\le H$, $\sqrt H\le P$ and $2\sqrt{cH}\le P$. In addition to the partial Legendre coordinates, the proof needs two estimates.

* **Axial slope.** With $s=1+|p|/P$, assume $|q(p)|\le CPA s^{3/2}$.
* **Transverse slope.** For $t\ge1$, $|p|\le2tP$ and $|v|\le H$, assume $|U_y(T(p,v),v)|\le Ct AP/\sqrt H$.

To see why the constants are independent of the splitting height, first [bound the difference of the fluxes on an interval](P21481/PlaneNearL1.lean). Its integral in absolute value grows at most quadratically in the interval scale. On the [dyadic bands](P21481/PlaneWindowCover.lean), the kernel derivative decays as the fourth power. [Summing these bounds](P21481/PlaneWindowWeighted.lean) gives an [integrable error at each height](P21481/PlaneLowFluxSlice.lean). Finally [integrate the inverse square root of height](P21481/PlaneLowFluxError.lean).

This proves the low-height calculation conditional on the two slope estimates and the scale inequalities. The next step fixes the splitting height and eliminates the separate transverse assumption.

## Eliminating the transverse slope hypothesis

Fix $H=P\sqrt P$. [The reduction to axial data](P21481/PlaneNearFromAxis.lean) proves the low-height conclusion for all sufficiently large $P$ from the limiting profile, the partial Legendre coordinates and three properties of $A=A(P)$ and $q(p)=T(p,0)$.

* $A$ is eventually positive.
* $\log A/\log P\to 0$.
* $|q(p)|\le C PA(1+|p|/P)^{3/2}$ uniformly in $p$ for all sufficiently large $P$.

The first two give [the required scales](P21481/PlaneSplitHeight.lean), including $A^8P\ge1$ and $PA\le H$. The transverse bound uses the following argument.

1. [Control the inverse slope](P21481/PlaneChartInverseBound.lean) by $K(1+|p|+|v|)^2$ using the axial profile and the eighth power of the transverse derivative.
2. [Take the 32nd power](P21481/PlaneChartPowers.lean) of the transverse derivative at $(T(p,v),v)$. For $t\ge1$, $|p|\le 2tP$ and $|v|\le H$, its absolute value to this power is at most a constant times $t^2P^4$.
3. Since $(AP/\sqrt H)^8\ge P$, [taking roots](P21481/PlaneVerticalWindow.lean) yields the required [uniform bound](P21481/PlaneChartWindow.lean) by a constant times $t AP/\sqrt H$.

This argument needs no sharp logarithmic asymptotic for $A$.

## Why the axial moment is positive

Write $q(p)=T(p,0)$. For every $P\ge1$ the [moment estimate](P21481/PlaneMomentLower.lean) gives

$$
0<q(P)-q(-P)\le324P A(P).
$$

The [inverse is strictly increasing](P21481/PlaneAxisIntegrable.lean) because it is monotone and applying the horizontal derivative recovers $p$. The quadratic bound on $T$ makes the defining integral for $A(P)$ absolutely convergent. [Reflecting the integration variable](P21481/PlaneMomentPair.lean) gives

```math
2A(P)=\int_{\mathbb R}-\mathsf P_P'(p)\big(q(p)-q(-p)\big)\,dp.
```

The integrand is nonnegative everywhere. Restrict to $[P,2P]$, where [the kernel derivative](P21481/PlaneKernelBandLower.lean) satisfies $-\mathsf P_P'(p)\ge 1/(162P^2)$. Monotonicity bounds the other factor below by $q(P)-q(-P)$. No symmetry of the potential is needed.

The [updated low-height theorem](P21481/PlaneNearAxialReduction.lean) now needs just the logarithmic growth rate of $A$ and the uniform bound on the normalized inverse slope, in addition to the previously established geometric and coordinate data.

## The low-height term from the profile

[Theorem plane_near_profile](P21481/PlaneNearProfile.lean) proves the low-height formula at $H=P\sqrt P$ from the geometric profile and the partial Legendre coordinates. It requires no separate estimate on $A$ or the inverse slopes. The argument for the two missing estimates is as follows.

1. **Use the profile at fixed dilations.** Along either ray let $g$ be the restriction of $U$ and $X$ the outward derivative. Write $M$ for the spherical maximum. Since [the rescaled values](P21481/PlaneAxisDilate.lean) converge to $a^2$ at $ar$, [secants at fixed multiples of $r$](P21481/PlaneRaySecants.lean) give
   $M(r)/2\le r X(r)\le 3M(r)$ and $4X(r)<X(8r)$ eventually.
2. **Invert the derivative.** For the outward inverse slope $u$, [the secant bounds](P21481/PlaneRayGrowth.lean) give $u(4P)\le 8u(P)$ eventually. [Iteration](P21481/PlaneRayScale.lean) yields the exponent $3/2$. Since $P u(P)$ is comparable to $M(u(P))$, [the logarithmic growth exponent of $u$](P21481/PlaneRayExponent.lean) is one.
3. **Combine both rays.** For $q(p)=T(p,0)$ put $B(P)=\max(q(P),-q(-P))$. [The kernel moment bounds](P21481/PlaneSpanBound.lean) give $B(P)/324\le P A(P)\le 768 B(P)$ for all sufficiently large $P$. Hence [the paired estimate](P21481/PlaneAxialPair.lean) gives both $\log A(P)/\log P\to0$ and the uniform normalized slope bound.

The other part of the balance involves the integral above the splitting height. The estimates here do not yet identify the leading constant in the asymptotic of $A(P)$.

## Comparing the two kernel scales

For $q(p)=T(p,0)$ define the [smoothed moment](P21481/PlaneSmoothedMoment.lean) by

```math
A_P(y)=-\int_{\mathbb R}\partial_p\Phi_P(p,y)\,q(p)\,dp,
\qquad s=2\sqrt{cy}.
```

The [two-scale theorem](P21481/PlaneMomentScales.lean) uses the monotonicity, continuity and [two ray estimates](P21481/PlaneAxisRays.lean) of the inverse slope. For sufficiently large $P$ and $s\le P$ it gives

```math
|A_P(y)-A(P)|\le K A(P)\,s/P.
```

For sufficiently large $s$ and every $0<r\le s$ it gives $|A_r(y)-A(s)|\le K A(s) r/s$. The same [kernel error estimate](P21481/PlaneMomentKernelError.lean) applies in both orders of the convolution.

For $s\ge P$ the [growth bound](P21481/PlaneMomentGrowth.lean) gives $A(s)\le K A(P)\sqrt{s/P}$. Applying the comparison at $r=P$ and $r=1$ yields [the tail estimate](P21481/PlaneMomentTail.lean)

$$
|A_P(y)-A_1(y)|\le D A(P)\sqrt{P/s}.
$$

The right side decays like $y^{-1/4}$ for fixed $P$.

### Adding the height integrals

Put $H=P\sqrt P$ and $b=P^2/(4c)$, with $c>0$ fixed. Denote the [low-height contribution](#the-low-height-term-from-the-profile) by $N(P)$. The [middle interval](P21481/PlaneMiddleIntegral.lean) and [tail](P21481/PlaneTailIntegral.lean) satisfy

```math
\int_0^b |A_P(y)-A(P)|\,\frac{dy}{y}
+\int_b^\infty |A_P(y)-A_1(y)|\,\frac{dy}{y}
\lesssim A(P).
```

After division by $y$, the respective bounds are proportional to $y^{-1/2}$ near zero and $y^{-5/4}$ at infinity. [Integrating the constant moment](P21481/PlaneLogInterval.lean) over $(H,b]$ and adding $N(P)$ now gives the [combined estimate](P21481/PlaneCombinedHeight.lean)

```math
N(P)+\int_H^b A_P(y)\,\frac{dy}{y}
+\int_b^\infty (A_P(y)-A_1(y))\,\frac{dy}{y}
=A(P)\log\frac{P}{A(P)}+O(A(P)).
```

The [logarithm calculation](P21481/PlaneHeightSum.lean) absorbs the fixed factor $4c$ in the error.

### Subtracting the reference kernel

For fixed $c>0$, write $b_R=R^2/(4c)$ and $s=\sqrt{4cy}$. The [fixed-scale theorem](P21481/PlaneFixedBalance.lean) gives, for sufficiently large $P$,

```math
\left|\int_1^{b_P} A_1(y)\,\frac{dy}{y}
-2\int_1^P A(s)\,\frac{ds}{s}\right|\le K.
```

The constant may depend on the profile and $c$. To see why it is independent of $P$, fix a sufficiently large $R$ with $b_R\ge1$. For $y\ge b_R$ the [pointwise error](P21481/PlaneFixedPoint.lean) is at most $D A(R)(b_R/y)^{1/4}$. Its [absolute integral](P21481/PlaneFixedIntegral.lean) against $dy/y$ is at most $4D A(R)$. The [change of variables](P21481/PlaneFixedChange.lean) takes $b_R,b_P$ to $R,P$ exactly. The two [compact integrals](P21481/PlaneFixedCompact.lean) starting at one are constants.

[Subtracting this term](P21481/PlaneMomentBalance.lean) from the preceding three contributions gives the moment expression with error $O(1+A(P))$. This calculation still uses the linearized flux above the splitting height. The comparison with the nonlinear Green identity follows below.

### Linearizing the flux

The [scalar estimate](P21481/PlaneFluxRemainder.lean)

$$
|\mathrm{arsinh} x-x|\le |x|^{3/2}
$$

applies separately at $y$ and $-y$. Subtracting $T(p,0)/y$ from the flux cancels the remaining linear terms. For a kernel derivative $k$ and a length $L>0$, suppose

$$
|k(p)|\le\frac{4872L^2}{(L+|p|)^4},\qquad
|T(p,\pm y)/y|^3\le M^2(1+|p|/L)^4,\qquad M\ge0.
$$

Then the [horizontal integral](P21481/PlaneFluxSliceRemainder.lean) of the absolute error is bounded by $19488M/L$.

### Integrating the nonlinear error

Let $L=\max(P,\sqrt{4cy})$. The [inverse slope estimate](P21481/PlaneHighGrowth.lean) follows by testing the supporting planes at two opposite axial slopes. The [ray exponent](P21481/PlaneRayUpperPower.lean) controls their contact points, and the [sixteenth power bound](P21481/PlaneAxisVerticalCost.lean) on transverse slopes controls the cost of moving away from the axis. Together they give

$$
|T(p,\pm y)|\le K(L+|p|)^{9/8}.
$$

For $y\ge P\sqrt P$ and $P\ge 1$ we have $L\le (1+2\sqrt c)y^{2/3}$. Thus the [horizontal integral estimate](P21481/PlaneHighSlice.lean) and [exponent calculation](P21481/PlaneHighCost.lean) give

```math
\int_{\mathbb R} |\partial_p\Phi_P(p,y)|\,|F(y,p)-T(p,0)/y|\,dp
\lesssim L^{11/16}y^{-3/2}\lesssim y^{-25/24}.
```

The [product integral](P21481/PlaneHighIntegral.lean) converges absolutely. The [profile theorem](P21481/PlaneHighProfile.lean) bounds it by a single constant for every $P\ge 1$ under the planar growth and coordinate hypotheses. It therefore covers both nonlinear errors above their respective splitting heights. The pairing is given below.

### One inverse map for all kernels

The Green identity supplies an inverse map $T$ for each parameter $P>1$. Why can we keep $T$ fixed as $P$ varies? For two choices $T,S$ and $p<q$, the supporting-plane inequalities imply $T(p,y)\le S(q,y)$. Let $q$ decrease to $p$ and exchange the two choices. [Uniqueness](P21481/PlaneCoordinatesUnique.lean) gives a [common coordinate system](P21481/PlaneCommonGreen.lean).

Write $G_P(y,p)=\partial_p\Phi_P(p,y)F(y,p)$. The [Green difference](P21481/PlaneGreenDifference.lean) is absolutely integrable over all positive heights and has integral zero. Choose one sufficiently large $P$ for the low-height estimate. On $0<y\le 1$ both $G_P$ and $G_P-G_1$ are absolutely integrable, hence so is [their difference](P21481/PlaneReferenceLow.lean) $G_1$. The [profile theorem](P21481/PlaneReferenceProfile.lean) records this together with the common Green identities. This argument avoids separating the two kernels over the infinite tail.

### The logarithmic balance

The [entire-solution theorem](P21481/PlaneEntireLogBalance.lean) starts with a two-dimensional nonradial entire potential with exact singular radial measure and the explicit phase 1 literature hypotheses. It applies [the planar Green theorem](P21481/PlaneGreen.lean) in each orthonormal frame aligned with the limiting line.

To see the cancellation, let $g_P(y)=\int_{\mathbb R} G_P(y,p) dp$ and $a_P(y)=A_P(y)/y$. Since the moment includes a minus sign, the high-height error is $g_P+a_P$. Its [absolute integral is bounded](P21481/PlaneFluxFubini.lean) using [the linear term](P21481/PlaneLinearSlice.lean). Write $E_P=\int_H^\infty (g_P+a_P)$ and $E_1=\int_1^\infty (g_1+a_1)$.

The [Green difference integrates to zero](P21481/PlaneRowFubini.lean). [Splitting at the common height](P21481/PlaneCutGreen.lean) $b=P^2/(4c)$ gives the exact identity

$$
-\int_0^H g_P + \int_H^b a_P + \int_b^\infty(a_P-a_1)-\int_1^b a_1
=E_P-E_1-\int_0^1 g_1.
$$

The right side is bounded independently of $P$. The [moment calculation](P21481/PlaneMomentBalance.lean) evaluates the left side up to $O(1+A(P))$. Combining the estimates proves the [logarithmic balance](P21481/PlaneLogBalance.lean)

$$
A(P)\log\frac{P}{A(P)}=2\int_1^P A(s)\frac{ds}{s}+O(1+A(P)).
$$

This is an intermediate equation in the proof of the planar theorem. The moment limit is established below. The final transfer is given below.

### From the balance to a limit

Put $q(P)=T(P,0)$ and suppose $P\le Bq(P)\log P$ for all sufficiently large $P$. The [moment lower bound](P21481/PlaneMomentFloor.lean) gives $A(P)\log P\ge c>0$. By [continuity of the moment](P21481/PlaneMomentContinuous.lean), the [primitive](P21481/PlaneLogPrimitive.lean)

```math
J(t)=\int_1^{e^t} A(s)\,\frac{ds}{s}
```

has derivative $a(t)=A(e^t)$ for $t>0$. The lower bound gives [divergence of the primitive](P21481/PlaneOdeDivergence.lean) by comparison with $c\log t$.

The [first estimate](P21481/PlaneOdeCoarse.lean) gives $3J/2\le ta\le 3J$ eventually. Comparing $\log J$ with multiples of $\log t$ yields [bounds on the derivative](P21481/PlaneOdeLogBounds.lean), namely $1\le a(t)\le t^3$ for large $t$. Substitution into the balance gives the [sharper inequality](P21481/PlaneOdeSharp.lean)

$$
\left|\frac{a(t)}{J(t)}-\frac2t\right|\le K\frac{\log t}{t^2}.
$$

Adding and subtracting $K(1+\log t)/t$ makes $\log J(t)-2\log t$ [monotone in opposite directions](P21481/PlaneOdeBarrier.lean). Both corrections tend to zero, giving a finite limit. Thus [the differential inequality](P21481/PlaneOdeAsymptotic.lean) implies $J(t)/t^2\to b>0$ and $a(t)/t\to2b$. The [moment theorem](P21481/PlaneRayMomentLimit.lean) returns to $P$ and records the axial lower bound explicitly.

### The axial lower bound from sections

Write $K_t=\{f^*\le t\}$ and $q(P)=T(P,0)$. For a nonradial entire solution in the plane the [splitting estimate](P21481/PlaneLogDiameter.lean), with [density normalization](P21481/PlaneEntireDiameter.lean), gives $\mathrm{diam}(K_t)^2\le Ct\log t$ for large $t$.

Use the particular height $t=Pq(P)$. At $x=q(P)e$ the gradient $z$ has axial component $P$. The support inequality gives $f^*(z)=\langle z,x\rangle-f(x)\le Pq(P)$. Since $0\in K_t$, [both points in the section](P21481/PlaneAxialSection.lean) give

$$
P^2\le\mathrm{diam}(K_t)^2\le C Pq(P)\log(Pq(P)).
$$

The ray exponent yields $\log q(P)\le 2\log P$ eventually. Cancelling $P$ proves the [required bound](P21481/PlaneDiameterFloor.lean) $P\le3Cq(P)\log P$. Thus the [entire moment theorem](P21481/PlaneEntireMomentLimit.lean) derives the positive finite limit from the planar equation with the same phase 1 literature hypotheses as the Green theorem.

### The planar logarithmic asymptotic

[The planar theorem](P21481/PlaneLogAsymptotic.lean) gives a unit vector $e$ and a positive constant $c_U$ for every normalized nonradial entire solution of the exact equation in dimension two, relative to the phase 1 literature hypotheses. The convergence is locally uniform in the full spatial variable.

Here is a direct way to recover the potential from the moment. Write $M=M_U(R)$, $P=M/R$ and $q(p)=T(p,0)$. The [scale tends to infinity](P21481/PlaneNaturalScale.lean) and $\log P/\log R\to1$. On the limiting axis, the rescaled potential converges to $x^2$. Testing supporting lines on either side of $u/2$ gives the [inverse limit](P21481/PlaneInverseLimit.lean)

$$
q(Pu)/R\longrightarrow u/2.
$$

The [two ray bounds](P21481/PlaneMomentDomination.lean) give $|q(Pu)/R|\le8(1+|u|)^2$ for all $u$ and all sufficiently large $R$. [Dilating the kernel](P21481/PlaneMomentDilation.lean) and applying [dominated convergence](P21481/PlaneMomentDct.lean) yields

```math
\frac{P}{R}A(P)\longrightarrow d
=-\int_{\mathbb R}\mathsf{P}_1'(u)\frac u2\,du>0.
```

[Positivity](P21481/PlaneMomentPositiveModel.lean) suffices here. Dividing by $A(P)/\log R\to2b$ gives the [scalar normalization](P21481/PlaneScalarTransfer.lean) $M_U(R)\log R/R^2\to d/(2b)$. The [profile transfer](P21481/PlaneProfileTransfer.lean) multiplies this scalar limit by the locally uniform normalized profile. The [rank-one projection formula](P21481/PlaneLineProjection.lean) gives the claimed square of the inner product.

### Diameter of planar dual sections

The [entire solution theorem](P21481/PlaneEntireExactDiameter.lean) proves the diameter part of the transverse corollary. It supplies the potential limit and the diameter limit together, with the same axis and coefficient.

Put $R=\sqrt{t\log t}$, $S=t/R$ and $a=1/\sqrt{2c_U}$. The [rescaled potential](P21481/PlaneSectionProfile.lean) $F_t(x)=U(Rx)/t$ tends locally uniformly to $2c_U\langle x,e\rangle^2$. Its limit on the sphere of radius $a$ is at most one. For $p\in K_t$, test the defining inequality in the direction of $p$ on this sphere. This gives $a\|p\|/S\le 2+o(1)$ [uniformly in the direction](P21481/PlaneSectionUpperLimit.lean).

For the reverse bound, take $x=ae$ and $x=-ae$. On either ray, $F_t(sx)\to s^2$. The [secant inequalities](P21481/PlaneUnitSecant.lean) at $s=1$ imply that the slope $z=\nabla U(Rx)$ satisfies $\langle z,Rx\rangle/t\to 2$. Its conjugate cost divided by $t$ therefore tends to one. Divide $z$ by the larger of one and this ratio. The [resulting point](P21481/PlaneSectionWitness.lean) belongs to $K_t$ and has the same limiting scaled projection. The [two points](P21481/PlaneSectionLowerLimit.lean) have opposite limiting projections of magnitude $2/a$ in units of $S$. The [bounds agree](P21481/PlaneExactDiameter.lean) at $4/a$.

### Why no projection is bounded

The [planar result](P21481/PlaneEntireUnbounded.lean) holds for the orthogonal complement of every line, in particular for the one perpendicular to the limiting axis. Here is a proof independent of the estimate for transverse length.

Write $d_t=\mathrm{diam} K_t$. A bounded projection would place every $K_t$ in a strip of fixed width, so the [cylinder estimate](P21481/CylinderSectionVolume.lean) would give $\mu(K_t)\le A d_t$. Slopes above the open ball of radius $t/d_t$ lie in $K_t$. The exact equation therefore gives the [lower bound](P21481/PlaneExactVolumeFloor.lean) $\mu(K_t)\ge Dt/d_t$ in the normalization of the radial measure. Together these estimates force $D\le A d_t^2/t$, [contradicting the diameter asymptotic](P21481/PlaneLogObstruction.lean).

### The logarithmic contribution to planar section volume

For a normalized planar solution with a rank-one split, write $V_t$ for the volume factor of a section frame, $d_t$ for the diameter and $\ell_1,\ell_2$ for the long and short lengths. The [frame volume estimate](P21481/PlaneFrameVolume.lean) gives $V_t d_t\asymp t\log t$.

To get the lower bound, [pack disjoint balls](P21481/PlanePackedAxis.lean) of radius one half along the short axis in the preimage of the unit ball under the normalized adjoint. At integer distance $i$ the [radial mass](P21481/PlanePackedMass.lean) is bounded below by a fixed multiple of $1/(i+1)$. A [harmonic sum](P21481/PlaneHarmonicFloor.lean) therefore bounds the [angular moment](P21481/PlaneMomentLogFloor.lean) from below by a multiple of $\log(\ell_1/(2\ell_2))$. The [axis estimates](P21481/PlaneRatioLog.lean) make this at least a multiple of $\log t$. The [slab bound](P21481/SlabMomentUpper.lean) supplies the other direction.

### The transverse length

The [combined theorem](P21481/PlaneTransverseCorollary.lean) uses one unit vector $e$ and one coefficient $c_U$ for the planar limit and the diameter. It measures the section on the orthogonal complement of the span of $e$. Any Haar length on this line works, with comparison constants allowed to depend on its normalization.

Write $S_t$ for that length. The [short-plane estimate](P21481/ShortPlane.lean) compares $S_t$ with $V_t/d_t$. Multiplying by $d_t^2$ gives the [product estimate](P21481/PlaneSliceProduct.lean) $S_t d_t^2\asymp t\log t$. The [rescaling argument](P21481/PlaneSliceRescale.lean) restores the original density. The [uniqueness of the limiting line](P21481/PlaneGrowthUnique.lean) identifies this slice with the one in the planar theorem. Since $d_t^2\sim 32c_U t/\log t$, the [two bounds](P21481/PlaneLengthArithmetic.lean) give $S_t\asymp(\log t)^2$.

### Geometry of a radial tangent

Suppose the [rescaled quantile maps](P21481/MedianZoom.lean) converge locally uniformly to $R\|x\|^{1/d-1}x$ with $R>0$. The [geometric conclusions](P21481/MedianTangentGeometry.lean) hold both along sequences and as the scale decreases to zero.

* A boundary median has an [outward normal ray](P21481/MedianEscape.lean) on which the quantile map is constant. Even [one sphere](P21481/MedianZoomInterior.lean) with error strictly less than $R$ rules this out. The median lies in the open support and the rank map covers the open unit ball.
* The [rescaled central region](P21481/MedianZoomRegion.lean) is the image of the closed unit ball under the rescaled quantile map. Uniform convergence on this ball gives [Hausdorff convergence of the images](P21481/MedianImageLimit.lean). The [limiting image](P21481/MedianProfileBall.lean) is exactly the closed ball of radius $R$.

The [tangent theorem](P21481/MedianTangent.lean#L47) proves the forward implication from density convergence and combines it with the converse.

### The limiting conditional law

The [conditional limit theorem](P21481/MedianConditionalLimit.lean) assumes the radial quantile limit. It proves convergence against every bounded continuous real function, along a sequence or as the rank radius tends to zero.

Conditioning the rank law on the closed ball of radius $a$ is exactly [dilation by $a$](P21481/MedianRankCondition.lean) of the original rank law. The [region identity](P21481/GradientRegions.lean) thus identifies the rescaled conditional observations with the image of that fixed probability under the rescaled quantile map. [Dominated convergence](P21481/MedianTestLimit.lean) passes to the radial limit.

For radius one the limit map inverts $y\mapsto\|y\|^{d-1}y$. The [unit law](P21481/MedianUnitLaw.lean) follows from the ball transport calculation. [Scaling the law](P21481/MedianProfileLaw.lean) gives normalized volume on the closed ball of radius $R$. Spheres are null for both measures.

### From the quantile limit to the observation measure

Write $m=Q(0)$ and let $R$ be the coefficient of the radial quantile limit. For every continuous compactly supported test $g$, the [rescaled target measure](P21481/MedianVagueLimit.lean) satisfies

```math
\frac{1}{a}\int g\left(\frac{y-m}{a^{1/d}}\right)\,dP(y)
\longrightarrow \frac{1}{R^d\omega_d}\int g\,d\mu .
```

Choose $s$ so that the support of $g$ lies strictly inside the ball of radius $Rs$. The radial component of the quantile is [monotone along each ray](P21481/MedianRayMonotone.lean). Testing on the sphere of radius $as^d$ therefore [localizes all contributing ranks](P21481/MedianPullback.lean) inside that sphere. [Rescaling the rank integral](P21481/MedianLocalRankTest.lean) reduces the limit to [integration on a fixed ball](P21481/MedianDilatedTest.lean). Its volume cancels the auxiliary scale $s$.

### Testing the density against integrable functions

The [converse direction of the tangent theorem](P21481/MedianTangentConverse.lean) starts with the radial quantile limit of coefficient $R=(b\omega_d)^{-1/d}$. It gives $m\in X$ and, for every compactly supported $f\in L^1(\mu)$,

```math
\int \left(p(m+sx)-b\,\mathbf{1}_X(m+sx)\right) f(x)\,d\mu(x)\longrightarrow 0,
\qquad s=a^{1/d}.
```

The [change of variables](P21481/MedianDensityChange.lean) converts the observation measure limit to the density pairing for continuous tests. The [local density bound](P21481/MedianLocalBound.lean) supplies a single constant on a fixed neighborhood of the median. For each compact support the rescaled points eventually enter this neighborhood. This order of quantifiers makes the [approximation error](P21481/MedianPairError.lean) uniform even as the support of the continuous approximant changes. The [extension to integrable tests](P21481/MedianWeakTests.lean) and [support indicator](P21481/MedianDensityTests.lean) give the stated limit.

### From relative Lebesgue values to weak-star tests

Extend $p$ by zero outside the open support $X$. Suppose the average of $|p-b|$ on $X\cap B_r(m)$ tends to zero. How much of the ball must lie inside $X$?

Only the upper bound $|X\cap B_r(m)|\le |B_r(m)|$ is needed. Multiply the [mean error](P21481/MedianMassError.lean) by this volume and [change variables](P21481/MedianBallChange.lean) with $r=sR$. The factor $s^{-d}$ cancels, giving [local integral convergence](P21481/MedianRelativeLimit.lean) on each fixed ball $B_R(0)$. The [local density bound](P21481/MedianErrorBound.lean) controls the error when [approximating integrable tests](P21481/MedianStrongTests.lean) by bounded ones.

Thus [condition (1)](P21481/MedianRelativeTests.lean) holds along the full limit $s=a^{1/d}\downarrow0$. The argument allows $m$ on the boundary.

### Testing on moving subgradient images

The weak-star hypothesis tests a fixed set, yet the subgradient images $E_i=\partial u_i(A)$ vary with the scale. For a compact $A$, let $E=\partial U(A)$.

1. Under pointwise convergence along an ultrafilter, expanding domains and uniform slope bounds on $A$, [every open neighbourhood of $E$ eventually contains $E_i$](P21481/MedianImageUpper.lean).
2. Suppose also that $E$ is compact, $E_i$ measurable and $|E_i|\to |E|$. Inside a common compact bound $K$, take a fixed test set $O$ by intersecting $K$ with an open neighbourhood of $E$ of nearly minimal volume. For a locally bounded error $q_i$, the [cost of replacing the test set](P21481/MedianMovingTest.lean) is at most $C(|O|-|E_i|)$.
3. If $m+s_i E_i\subset\overline X$, the null boundary of the convex support permits [removal of the support indicator](P21481/MedianMovingDensity.lean) almost everywhere on $E_i$.

Thus if the scaled transport integral over $E_i$ is eventually $r$, then [the limiting mass is $r=b|E|$](P21481/MedianImageMass.lean). The next two steps supply the transport identity and volume convergence.

### The transport identity at small scales

Put $m=Q(0)$ and $a=s^d$. Subtract the supporting plane at zero and rescale the potential by

$$
u_s(x)=\frac{u(ax)-u(0)-a\langle m,x\rangle}{as}.
$$

For a compact rank set $A$, write $E_s=\partial u_s(A)$. The [slope transformation](P21481/MedianSlopePreimage.lean) gives $m+sE_s=\partial u(aA)$. For sufficiently small $s$, [compactness](P21481/MedianCompactImage.lean) and [change of variables](P21481/MedianScaledIntegral.lean) give the [exact transport identity](P21481/MedianScaledTransport.lean)

```math
\int_{E_s}p(m+sy)\,dy=\frac{P(\partial u(aA))}{s^d}=\frac{\nu(aA)}{a}=\nu(A),
```

where $\nu$ is the singular radial measure. This argument does not require an interior median.

Along any ultrafilter approaching zero from above satisfying the weak-star condition, [the normalized potentials have a pointwise limit](P21481/MedianTangentExtract.lean) on the whole space. It is convex and satisfies $0\le U(z)\le L\|z\|^{1+1/d}$. For every compact $A$, the image volumes converge and the limiting mass identity holds.

### Why the subgradient image volumes converge

Fix a compact rank set $A$. Pointwise convergence and local slope bounds give the [upper estimate](P21481/MedianImageUpper.lean) by outer approximation. For the lower estimate, enclose $A$ in the interior of a slightly larger compact set $K$.

1. Restrict the convex conjugate to ranks in $K$. Its differentiability almost everywhere gives [unique maximizing ranks](P21481/MedianUniqueRanks.lean) on a compact subset of $\partial U(A)$ of arbitrarily close volume.
2. For these slopes, [minimizing the tilted potentials on $K$](P21481/MedianRankCoverage.lean) eventually produces only interior minimizers. A boundary minimizer persisting along the ultrafilter would give a second maximizing rank in the limit.
3. The [scaled upper measure comparison](P21481/MedianMassDomination.lean) bounds the contribution of $K\setminus A$ by a fixed locally finite measure of this thin layer. Outer regularity makes that error arbitrarily small.

This proves [volume convergence on compact sets](P21481/MedianCompactVolume.lean) without an extra stability hypothesis. [Exhausting open sets by compact sets](P21481/MedianBorelMass.lean) then extends the mass identity to every Borel set. The [resulting entire potential](P21481/MedianEntireTangent.lean) satisfies

$$
U(0)=0,\qquad 0\le U(z)\le L\|z\|^{1+1/d},\qquad \mathrm{MA}_U=b^{-1}\nu.
$$

### The tangent at the median

The two statements [median_tangent and median_tangent_relative](P21481/MedianTangent.lean) cover the equivalence along a sequence, its consequences and the full limit at a relative Lebesgue value. The first uses a nontrivial countably generated filter, including the sequence filter. The second takes the positive neighbourhood filter at zero.

* **Density to quantiles.** The [global growth bound excludes the fast branch](P21481/MedianCriticalGrowth.lean). The [Liouville theorem at zero error](P21481/MedianRigidity.lean) therefore fixes the limiting potential. Its [unique slope](P21481/MedianModelSlopes.lean) is the claimed radial map, including at zero.
* **Uniformity.** The [local bound](P21481/MedianZoomBound.lean) controls slopes on compact sets. If uniform convergence failed, two distinct limiting slopes would occur at a common rank. [Compactness of the graphs](P21481/MedianUniformSlopes.lean) rules this out. [Passing from ultrafilters to the given scales](P21481/MedianTangentForward.lean) preserves the original sequence.
* **Quantiles to density.** The [converse](P21481/MedianTangentConverse.lean) gives the interior conclusion and convergence against all compactly supported integrable tests. The combined statement also includes the range, rescaled sets and bounded continuous tests of the conditional laws.

The transport input is the gradient pushforward on the unit ball. The proof uses the same contact sum rule as the range theorem and the explicit literature hypotheses of [Liouville](P21481/Liouville.lean). The relative Lebesgue hypothesis is only needed for the full-scale corollary.

### Small density contrast

[The theorem](P21481/MedianContrast.lean) fixes the Euclidean space and volume, then chooses the threshold and the error constant before the transport data, the neighbourhood, $b$ and $\delta$. It uses the range and Liouville inputs and [existence of the Alexandrov measure](GUIDE.md#what-is-assumed).

1. [Local integration](P21481/ContrastLocalMass.lean) bounds the mass on rescaled slope images between $(1-\delta)b$ and $(1+\delta)b$ times their volume. The support boundary is null.
2. [Compactness and volume convergence](P21481/MedianTangentCompactness.lean) give these inequalities for [each limiting potential](P21481/ContrastTangent.lean). For $\delta\le 1/2$, [regularity of measures and inversion of the bounds](P21481/ContrastPinched.lean) give the Liouville hypotheses with $D=1/b$ and error $2\delta$ on every Borel set.
3. [Growth excludes the fast alternative](P21481/MedianCriticalGrowth.lean). The [radial estimate](P21481/ContrastModel.lean) on the unit sphere passes to the original scales by [compactness of directions and slopes](P21481/ContrastGraph.lean). The statement uses the limsup of the supremum over the entire sphere.
4. Choosing the threshold so that $C_d\delta<1$ excludes a stationary normal ray. The [range criterion](P21481/MedianEscape.lean) yields interiority and the full open rank ball.

### Vanishing lower mean oscillation

The [oscillation corollary](P21481/MedianOscillation.lean) uses the lower limit of the infimum over **all real constants** at each radius. It requires neither a fixed minimizing constant nor convergence at every scale.

1. On small balls the density lies almost everywhere in a fixed interval $[c,C]$ with $c>0$. [Projecting each candidate onto this interval](P21481/OscillationLocal.lean) can only improve its error. [Compactness](P21481/OscillationSelect.lean) gives one $b\in[c,C]$ with arbitrarily small mean errors.
2. For $T=n+1$, choose $0<r_n<1$ with mean error below $T^{-(d+1)}$. Set $s_n=r_n/T$. Then $s_n\to0$, and for each fixed $R\le T$ the [rescaled integral error](P21481/OscillationZoom.lean) on $B_R(0)$ is bounded by $\omega_d/T$.
3. [Local boundedness and approximation](P21481/OscillationTests.lean) give convergence against compactly supported integrable tests. Apply the [tangent theorem](P21481/MedianTangent.lean) with $a_n=s_n^d$ to conclude that $F(X)=B$.

Here $p$ is the zero extension off the open support, as in the tangent section of the paper. The proof uses the same explicit literature inputs as the tangent theorem.
