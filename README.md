# A singular Monge–Ampère equation and the center-outward median

**Qihang Wang and Weiye Li** · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Read the PDF](https://arxiv.org/pdf/2612.45031) · [Archived manuscript on Zenodo, v4](https://doi.org/10.5281/zenodo.25606870)

This Lean 4 project studies what a singular Monge–Ampère density tells us about the slopes of a convex function. Near the origin the slopes shrink to a single point. In center-outward transport that point is the median. When the median lies on the boundary, a whole cone of ranks can map to it.

**Partial formalization.** The local regularity theorem is proved. The median and range results are proved relative to the literature inputs below. The global classification and planar logarithmic law remain open in Lean.

[12-step proof plan](PROOF_PLAN.md) · [All 39 statements](Claims.md) · [Development history](HISTORY.md)

## A guide to the mathematics

Let $B$ be the open unit ball, $Q$ the quantile map, $X$ the open convex support and $m=Q(0)$. The links in the last column lead to Lean statements and proofs.

| Question | Result | Where to read |
|---|---|---|
| How fast do slopes concentrate? | For Monge–Ampère measure comparable to $\lvert x\rvert^{1-d}dx$, the slope diameter over a centered ball of radius $r$ is comparable to $r^{1/d}$. | [Statement](P21481/Reduction.lean#L20) · [Proof](P21481/LongAxes.lean#L71) |
| How large can a contact set be? | Its span has dimension $j$ with $2j<d-1$ under the normalized contact hypotheses. | [Contact dimension](P21481/ContactDimension.lean#L17) |
| Is the median unique? | Yes under the paper's density hypotheses. The proof also gives the two local rates. | [Median estimates](P21481/MedianRates.lean#L26) · [Full support](P21481/FullSupport.lean) |
| Which ranks are missing? | At a boundary median the missing ranks are $B\cap N_m$, where $N_m$ is the outer normal cone. Every admissible dimension occurs. | [Range](P21481/DistributionRange.lean#L15) · [Examples](P21481/RealizeNormalDimension.lean) · [Ray guide](RAY.md) · [Cone shapes](P21481/PrescribedCone.lean#L14) |
| What do the contours look like? | In the interior case they become concentric spheres. In the boundary case one homeomorphism turns all contours into spheres tangent at the origin. | [Both cases](P21481/ContourProperties.lean) · [Boundary map](P21481/BoundaryContours.lean#L14) |
| How flat must the support be at a boundary median? | For every small radius $r$, some point at that distance has projection onto the normal span of size at most $C r^{2(d-j)/(d-2j)}$. This exponent is sharp. | [Estimate](P21481/SupportFlatness.lean#L15) · [Examples](P21481/FlatOptimal.lean) · [Quadratic separation](P21481/QuadraticSeparation.lean#L11) |
| What survives affine rescaling? | Along one subsequence, every positive-height dual section converges locally uniformly in height and the rescaled measures converge against continuous compactly supported nonnegative tests. The angular measure has full support on the unit sphere of the limiting image. In rank one the limit gives equal weight to opposite rays. | [Joint theorem](P21481/Views.lean) · [Rank one](P21481/RankOneProjectedLimit.lean) · [Higher rank](P21481/PrincipalViewLaw.lean) |
| How far along each ray does the limiting gradient measure extend? | At every positive height $v$, the measure along a ray is Lebesgue measure up to the reciprocal right derivative of the support function. The angular average of this radius equals the section volume, and its second moment is uniformly bounded at fixed height. | [Cutoff lemma](P21481/CutoffLemma.lean) · [Moment identity](P21481/CutoffIntegral.lean) · [Bound](P21481/GradientVariation.lean) |
| How do the two terms of the functional converge? | After normalization, the height average converges by bounded convergence. For the polar term, compact tests suffice because the tails are uniformly small and the limiting boundary has zero mass. | [Original coordinates](P21481/OriginalFunctionalLimit.lean) · [Normalized limit](P21481/NormalizedFunctionalLimit.lean) · [Polar term](P21481/SectionPolarLimit.lean) · [Volume term](P21481/IntegratedVolumeLimit.lean) |
| How large is the functional? | At every positive height it is comparable to the section volume divided by the height to the power $γ$. The constants are explicit and independent of eccentricity. | [Before taking limits](P21481/SectionFunctionalBounds.lean) · [In the limit](P21481/LimitFunctionalBounds.lean) |
| Can one recover the functional from its derivative? | Yes on each compact interval of positive heights. The integrated volume and polar mass are both Lipschitz there, so the weighted functional is absolutely continuous. | [Local absolute continuity](P21481/LimitFunctionalAC.lean) · [Polar estimate](P21481/PolarMassAC.lean) |
| When does the angular term vanish? | At a fixed positive height, precisely when $z=1$ in almost every direction for the angular measure. | [Integral and equality](P21481/HeightLossIntegral.lean) · [Factorization](P21481/AngularLoss.lean) |
| What is the derivative of the limiting functional? | The dissipation formula holds as a right derivative at every positive height and as an ordinary derivative almost everywhere. | [Right derivative](P21481/HeightDissipationRight.lean) · [Almost everywhere](P21481/HeightDissipationAE.lean) · [Polar integral](P21481/PolarMassRight.lean) |
| Why is the limit nonincreasing? | The angular term has the required sign. The remaining estimate follows by splitting the support integral into a support gap and a radial derivative. | [Moment bound](P21481/HeightMomentBound.lean) · [Support gap](P21481/GapMassBound.lean) · [Radial estimate](P21481/RadialMassBound.lean) |
| What happens on an interval of constancy? | The support function on the limiting subspace follows a power law. After rescaling by $v^{-β}$, all projected sections on the interval coincide. | [Monotonicity and rigidity](P21481/HeightLimit.lean) · [Support values](P21481/AngularPowerRatio.lean) |
| Does the limiting height depend on all coordinates? | It is constant on each fiber of the projection onto the surviving directions. The projected bodies are the positive sublevel sets of the resulting convex function after epigraph closure. | [Fiber constancy](P21481/LimitHeightFiber.lean) · [Convex function](P21481/ProjectedHeight.lean) · [Closed sublevels](P21481/ProjectedSublevel.lean) |
| Where does the volume go under projection? | Each projected point carries the volume of its fiber, with a fixed normalization for the choice of coordinates. Integrating this weight over a sublevel recovers the original section volume. | [Projected weight](P21481/ProjectedWeight.lean) · [Slicing](P21481/HeightSlicing.lean) |
| What shape does the weight have? | When the projection has rank $k<d$, the power $w^{1/(d-k)}$ is concave by Brunn–Minkowski on the fibers. At full rank the weight is constant. | [Combined result](P21481/ProjectedWeightShape.lean) · [Fiber inequality](P21481/FiberWeightConcave.lean) |
| How large are the sections at extreme heights? | The volume is bounded above by a constant times $v^γ$ for $v≥1$ and below by a positive multiple of $v^γ$ for $0<v≤1$. At large heights the radius also grows at most as $v^γ$. | [Volume](P21481/TwoVolumeBounds.lean) · [Radius](P21481/LargeHeightBall.lean) |
| What happens when the cutoff is removed? | On the whole open height domain the gradient of the limiting height sends volume to the limiting rank measure. | [Measure identity](P21481/LimitGradientLaw.lean) · [Exhaustion](P21481/HeightExhaustion.lean) |
| Which law does the projected gradient satisfy? | The gradient of the projected height sends the weighted volume to a positive finite multiple of the radial reference measure. In one dimension this is a constant multiple of length. | [Both volume and pushforward formulas](P21481/FiberPush.lean) · [Rank one](P21481/ProjectedRankOne.lean) · [Higher ranks](P21481/ProjectedHighRank.lean) |
| What does the conjugate tell us? | It is finite everywhere with minimum zero. Its slope image contains the projected domain and lies in its closure. The slopes at zero are exactly the points common to all positive projected sections. | [Conjugate theorem](P21481/ProjectedConjugate.lean) · [Weighted measure formula](P21481/WeightedConjugateMass.lean) · [Separation](P21481/ZeroSlopeEpigraph.lean) |
| Can a nonzero point belong to every projected section? | No. A common nonzero point would force the volume at small heights to decay faster than the lower bound from monotonicity permits. Thus the conjugate has a unique slope at zero. | [Projected equation](P21481/ProjectedEquation.lean) · [Common intersection](P21481/CommonProjectionZero.lean) · [Slab estimate](P21481/ProjectedSlabBound.lean) |
| What do the original sections look like? | Divide by the diameter at height 1. The limit has unit diameter there and convergence is locally uniform in positive height. If the functional ratios tend to 1 at every integer power of two, the limiting sections satisfy $C(v)=v^β C(1)$. Roundness remains open. | [Diameter normalization](P21481/PhysicalLimit.lean) · [Dyadic argument](P21481/PlateauHomothety.lean) |
| What is the projected height on a plateau? | On the interior of the union of positive dilates of the unit section $K$, the height is the Minkowski functional of $K$ raised to $1/β$. This allows the origin to lie on the boundary. | [Gauge formula](P21481/DyadicGauge.lean) · [Domain](P21481/PlateauDomain.lean) |
| How does a transported pair determine the contact point? | For almost every transported pair, the radial projection of the source point is the gradient of the support function. The support value is positive and determines both the target radius and the gauge gradient. | [Almost everywhere](P21481/HomogeneousPairAE.lean) · [Pointwise](P21481/HomogeneousPair.lean) · [Euler identity](P21481/GaugePowerEuler.lean) |
| Which dimension determines the radial density? | In gauge radius and target direction, the density is proportional to $ρ^{d-1}/h(θ)$, even if only $k$ directions survive. The support value is positive almost everywhere on the sphere. Finite mass of the unit section gives a finite integral of its reciprocal. | [Joint law](P21481/JointRadialLaw.lean) · [Positivity](P21481/SupportPositiveSphereAE.lean) · [Finiteness](P21481/ReciprocalSupportFinite.lean) |
| Why does the rank-one correction disappear? | The derivative of radial projection kills the contact direction. For each $b>1$, the trace factor is $h/(bρ^b)$ and the cutoff cross term vanishes almost everywhere. | [Trace and cutoff identities](P21481/AngularTraceAE.lean) · [Change of power](P21481/GaugePowerHessian.lean) |
| How large can the integrated trace be? | For nonnegative support, $\int \mathrm{tr}(D^2h) \le (k-1)\int h$ on the sphere. The proof averages finite rotations and applies Fatou’s lemma. | [Spherical bound](P21481/SupportSphericalTrace.lean) · [Finite differences](P21481/SpinGap.lean) |
| Why are the two Hessians inverses? | The quadratic remainder controls every nearby supporting slope. Applying these estimates to a convex function and its conjugate proves that both Hessians are positive definite and mutually inverse at almost every transported pair. | [Proof](P21481/InverseHessiansAE.lean) · [Slope estimate](P21481/SecondExpansionSlopes.lean) · [Literature input](P21481/AlexandrovExpansion.lean) |
| Does the support Hessian exist on the sphere? | In almost every direction the Euclidean Hessian exists, is positive semidefinite and annihilates the radial vector. The gradient is a contact point of the body. | [Sphere theorem](P21481/SupportHessianSphere.lean) · [Transfer along rays](P21481/SecondExpansionOnRay.lean) |
| How does the support Hessian determine the inverse? | At almost every transported pair the inverse is the support Hessian plus the rank-one term $Y ⊗ Y/(dh)$, both scaled by $ρ/r$. The proof differentiates a choice of contact points. | [Angular inverse](P21481/AngularInverseAE.lean) · [Dual formula for positive support](P21481/HomogeneousConjugateValue.lean) |

### A short proof tour

For the boundary case, start with the [median fiber](P21481/MedianFiber.lean). The [sphere map](P21481/SphereCollapse.lean) identifies all unit normals. Its [radial extension](P21481/TangentRank.lean) sends the sphere of radius $a$ to a sphere of radius $a$ centered at $ae$ for one fixed unit vector $e$. The delicate point is continuity of the inverse at the point of tangency. The [normal limit estimate](P21481/QuantileNormalLimit.lean) handles sequences whose ranks approach the unit sphere.

## What is assumed?

Phase 1 treats earlier literature as explicit hypotheses. The transport results start with a convex potential and its gradient pushforward as supplied by McCann. The full-support extension uses Figalli's differentiability away from zero. The range proof uses the decomposition direction of Rockafellar's sum rule. The weight estimate uses Brunn–Minkowski on open sets of finite measure. The second-order argument takes Alexandrov’s almost everywhere quadratic approximation theorem as input. See [precise inputs and uses](Claims.md#phase-1).

## Checking the proofs

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lakefile.toml). With Lean installed, run the following in the repository root.

```sh
lake exe cache get
lake build
```

[Root imports](P21481.lean) · [Axiom report](verification/sphere-trace-axioms.txt) · [Source checksums](verification/sphere-trace.sha256) · [Verification history](ROADMAP.md)

The reports record dependencies of checked Lean declarations. The [statement inventory](Claims.md) tracks correspondence with the paper separately.
