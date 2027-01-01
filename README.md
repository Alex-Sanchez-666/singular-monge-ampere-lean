# A singular Monge–Ampère equation and the center-outward median

**Qihang Wang and Weiye Li** · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [arXiv PDF](https://arxiv.org/pdf/2612.45031)

[Proof plan](PROOF_PLAN.md) · [39 statements and their hypotheses](Claims.md) · [Proof guide](#a-guide-to-the-mathematics) · [Build and audit](#checking-the-proofs)

## What does the paper prove?

How can a probability distribution have a unique median on the boundary of its support? The key estimate concerns a convex potential whose Monge–Ampère measure is comparable to $|x|^{1-d}\,dx$. Over a ball of radius $r$ centered at zero, the diameter of its slopes is comparable to $r^{1/d}$. As $r$ tends to zero, the slopes determine a single point, the center-outward median.

| Start here | Mathematical conclusion | Lean proof |
|---|---|---|
| Local regularity | The exponent $1/d$ gives matching upper and lower bounds. | [Long axes](P21481/LongAxes.lean#L71) |
| Transport | The median is unique. Its normal cone determines which ranks are missing. | [Median](P21481/MedianRates.lean#L26) · [Range](P21481/DistributionRange.lean#L15) |
| Geometry | At a boundary median, one homeomorphism turns the contours into spheres tangent at the origin. | [Boundary contours](P21481/BoundaryContours.lean#L14) |

## How far is the Lean formalization?

**Phase 1 covers 31 of 39 numbered statements, including the two-scale corollary as an implication from the Liouville branch.** Earlier results enter as [explicit hypotheses](#what-is-assumed). The count tracks statements of different difficulty.

- **Proved** · Steps 1–8 of the [12-step plan](PROOF_PLAN.md), including local regularity, the median, limiting sections and [splitting](Claims.md#splitting-on-one-solution).
- **In progress** · Step 9. The [two-scale corollary](Claims.md#the-liouville-branch-and-the-cylinder) is proved for the plane and dimension in the classification statement. An independent argument gives the [exact growth and profile](P21481/ExactSplitGrowthProfile.lean) from splitting for $k\ge 2$. [Ellipsoid exhaustion](Claims.md#continuity-and-the-entire-solution) now gives a nonradial entire solution with the prescribed block order. The full Liouville theorem remains open.
- **Still open** · The global classification and the planar logarithmic law are among the remaining results.

### A short proof tour

For the boundary case, start with the [median fiber](P21481/MedianFiber.lean). The [sphere map](P21481/SphereCollapse.lean) identifies all unit normals. Its [radial extension](P21481/TangentRank.lean) sends the sphere of radius $a$ to a sphere of radius $a$ centered at $ae$ for one fixed unit vector $e$. The delicate point is continuity of the inverse at the point of tangency. The [normal limit estimate](P21481/QuantileNormalLimit.lean) handles sequences whose ranks approach the unit sphere.

## A guide to the mathematics

Let $B$ be the open unit ball, $Q$ the quantile map, $X$ the open convex support and $m=Q(0)$. The links in the last column lead to Lean statements and proofs.

<details>
<summary><strong>Local estimates, the median and boundary geometry</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| How fast do slopes concentrate? | For Monge–Ampère measure comparable to $\lvert x\rvert^{1-d}dx$, the slope diameter over a centered ball of radius $r$ is comparable to $r^{1/d}$. | [Statement](P21481/Reduction.lean#L20) · [Proof](P21481/LongAxes.lean#L71) |
| How large can a contact set be? | Its span has dimension $j$ with $2j<d-1$ under the normalized contact hypotheses. | [Contact dimension](P21481/ContactDimension.lean#L17) |
| Is the median unique? | Yes under the paper's density hypotheses. The proof also gives the two local rates. | [Median estimates](P21481/MedianRates.lean#L26) · [Full support](P21481/FullSupport.lean) |
| Which ranks are missing? | At a boundary median the missing ranks are $B\cap N_m$, where $N_m$ is the outer normal cone. Every admissible dimension occurs. | [Range](P21481/DistributionRange.lean#L15) · [Examples](P21481/RealizeNormalDimension.lean) · [Ray guide](RAY.md) · [Cone shapes](P21481/PrescribedCone.lean#L14) |
| What do the contours look like? | In the interior case they become concentric spheres. In the boundary case one homeomorphism turns all contours into spheres tangent at the origin. | [Both cases](P21481/ContourProperties.lean) · [Boundary map](P21481/BoundaryContours.lean#L14) |
| How flat must the support be at a boundary median? | For every small radius $r$, some point at that distance has projection onto the normal span of size at most $C r^{2(d-j)/(d-2j)}$. This exponent is sharp. | [Estimate](P21481/SupportFlatness.lean#L15) · [Examples](P21481/FlatOptimal.lean) · [Quadratic separation](P21481/QuadraticSeparation.lean#L11) |

</details>

<details>
<summary><strong>Affine limits and the monotonicity formula</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| What survives affine rescaling? | Along one subsequence, every positive-height dual section converges locally uniformly in height and the rescaled measures converge against continuous compactly supported nonnegative tests. The angular measure has full support on the unit sphere of the limiting image. In rank one the limit gives equal weight to opposite rays. | [Joint theorem](P21481/Views.lean) · [Rank one](P21481/RankOneProjectedLimit.lean) · [Higher rank](P21481/PrincipalViewLaw.lean) |
| How far along each ray does the limiting gradient measure extend? | At every positive height $v$, the measure along a ray is Lebesgue measure up to the reciprocal right derivative of the support function. The angular average of this radius equals the section volume, and its second moment is uniformly bounded at fixed height. | [Cutoff lemma](P21481/CutoffLemma.lean) · [Moment identity](P21481/CutoffIntegral.lean) · [Bound](P21481/GradientVariation.lean) |
| How do the two terms of the functional converge? | After normalization, the height average converges by bounded convergence. For the polar term, compact tests suffice because the tails are uniformly small and the limiting boundary has zero mass. | [Original coordinates](P21481/OriginalFunctionalLimit.lean) · [Normalized limit](P21481/NormalizedFunctionalLimit.lean) · [Polar term](P21481/SectionPolarLimit.lean) · [Volume term](P21481/IntegratedVolumeLimit.lean) |
| How large is the functional? | At every positive height it is comparable to the section volume divided by the height to the power $γ$. The constants are explicit and independent of eccentricity. | [Before taking limits](P21481/SectionFunctionalBounds.lean) · [In the limit](P21481/LimitFunctionalBounds.lean) |
| Can one recover the functional from its derivative? | Yes on each compact interval of positive heights. The integrated volume and polar mass are both Lipschitz there, so the weighted functional is absolutely continuous. | [Local absolute continuity](P21481/LimitFunctionalAC.lean) · [Polar estimate](P21481/PolarMassAC.lean) |
| When does the angular term vanish? | At a fixed positive height, precisely when $z=1$ in almost every direction for the angular measure. | [Integral and equality](P21481/HeightLossIntegral.lean) · [Factorization](P21481/AngularLoss.lean) |
| What is the derivative of the limiting functional? | The dissipation formula holds as a right derivative at every positive height and as an ordinary derivative almost everywhere. | [Right derivative](P21481/HeightDissipationRight.lean) · [Almost everywhere](P21481/HeightDissipationAE.lean) · [Polar integral](P21481/PolarMassRight.lean) |
| Why is the limit nonincreasing? | The angular term has the required sign. The remaining estimate follows by splitting the support integral into a support gap and a radial derivative. | [Moment bound](P21481/HeightMomentBound.lean) · [Support gap](P21481/GapMassBound.lean) · [Radial estimate](P21481/RadialMassBound.lean) |
| What happens on an interval of constancy? | The support function on the limiting subspace follows a power law. After rescaling by $v^{-β}$, all projected sections on the interval coincide. | [Monotonicity and rigidity](P21481/HeightLimit.lean) · [Support values](P21481/AngularPowerRatio.lean) |

</details>

<details>
<summary><strong>Projection, weights and the conjugate equation</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| Does the limiting height depend on all coordinates? | It is constant on each fiber of the projection onto the surviving directions. The projected bodies are the positive sublevel sets of the resulting convex function after epigraph closure. | [Fiber constancy](P21481/LimitHeightFiber.lean) · [Convex function](P21481/ProjectedHeight.lean) · [Closed sublevels](P21481/ProjectedSublevel.lean) |
| Where does the volume go under projection? | Each projected point carries the volume of its fiber, with a fixed normalization for the choice of coordinates. Integrating this weight over a sublevel recovers the original section volume. | [Projected weight](P21481/ProjectedWeight.lean) · [Slicing](P21481/HeightSlicing.lean) |
| What shape does the weight have? | When the projection has rank $k<d$, the power $w^{1/(d-k)}$ is concave by Brunn–Minkowski on the fibers. At full rank the weight is constant. | [Combined result](P21481/ProjectedWeightShape.lean) · [Fiber inequality](P21481/FiberWeightConcave.lean) |
| How large are the sections at extreme heights? | The volume is bounded above by a constant times $v^γ$ for $v≥1$ and below by a positive multiple of $v^γ$ for $0<v≤1$. At large heights the radius also grows at most as $v^γ$. | [Volume](P21481/TwoVolumeBounds.lean) · [Radius](P21481/LargeHeightBall.lean) |
| What happens when the cutoff is removed? | On the whole open height domain the gradient of the limiting height sends volume to the limiting rank measure. | [Measure identity](P21481/LimitGradientLaw.lean) · [Exhaustion](P21481/HeightExhaustion.lean) |
| Which law does the projected gradient satisfy? | The gradient of the projected height sends the weighted volume to a positive finite multiple of the radial reference measure. In one dimension this is a constant multiple of length. | [Both volume and pushforward formulas](P21481/FiberPush.lean) · [Rank one](P21481/ProjectedRankOne.lean) · [Higher ranks](P21481/ProjectedHighRank.lean) |
| What does the conjugate tell us? | It is finite everywhere with minimum zero. Its slope image contains the projected domain and lies in its closure. The slopes at zero are exactly the points common to all positive projected sections. | [Conjugate theorem](P21481/ProjectedConjugate.lean) · [Weighted measure formula](P21481/WeightedConjugateMass.lean) · [Separation](P21481/ZeroSlopeEpigraph.lean) |
| Can a nonzero point belong to every projected section? | No. A common nonzero point would force the volume at small heights to decay faster than the lower bound from monotonicity permits. Thus the conjugate has a unique slope at zero. | [Projected equation](P21481/ProjectedEquation.lean) · [Common intersection](P21481/CommonProjectionZero.lean) · [Slab estimate](P21481/ProjectedSlabBound.lean) |

</details>

<details>
<summary><strong>Radial stability, growth and reflection</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| What does a plateau force? | If the functional ratios tend to one at all integer powers of two, the scalar sections converge to centered balls of radius $q_d v^β$, the scaled potentials converge locally uniformly to the radial solution and the functional tends to its radial value. This holds along the full sequence. | [Plateau lemma](P21481/PlateauLemma.lean) · [Subsequence argument](P21481/PlateauSectionConvergence.lean) |
| What happens away from the radial value? | For small mass error, a value below the radial threshold decreases by a fixed fraction at height $At$. A value above the upper threshold increases by a fixed fraction at $t/A$. The same constants work at every positive height. | [Propagation in height](P21481/PropagationInHeight.lean) · [Midpoint argument](P21481/MidpointControl.lean) |
| When does the potential approach the radial model globally? | If the height functional has a positive lower bound, small mass error forces small relative error at every nonzero point. The lower bound may depend on the potential. | [Qualitative stability](P21481/QualitativeStability.lean) · [Height control](P21481/UniformHeightControl.lean) |
| What does small density error imply? | For every $D>0$, either the radial estimate holds for the potential and all supporting slopes, or the conjugate sections lose a fixed power of volume growth. At zero error, critical growth forces the radial model. | [Preliminary rigidity](P21481/PreliminaryRigidity.lean) · [Proof guide](Claims.md#preliminary-rigidity) |
| How far apart are the two growth regimes? | For the exact normalized equation, either the potential is radial or its maximum on every sufficiently large sphere exceeds $cR^a$ for a fixed $a>1+1/d$. A qualitative version also holds for small mass error. | [Exact alternative](P21481/ExactRadialOrGrowth.lean) · [Growth gap](P21481/QualitativeGrowthGap.lean) |
| How is the reflection direction chosen? | Project onto the closed cone to find an interior dual direction. Every supporting slope pairs strictly positively with this direction at every nonzero point of the closed upper half-space. | [Dual direction](P21481/ConeDualUnit.lean) · [Weighted localization](P21481/WeightedLocalization.lean) · [Strict positivity](P21481/StrictSlopeOfProjectedMass.lean) |
| What happens on the unit hemisphere? | The potential exceeds its reflected value by at least a fixed positive constant times the distance to the equator’s plane. | [Uniform slope bound](P21481/UpperAnnulusSlopeGap.lean) · [Hemisphere comparison](P21481/HemisphereReflectionGap.lean) |
| Can the projected domain be a proper cone? | No. For positive codimension, if its closure is a cone, the projected domain fills the long space. | [Reflection lemma](P21481/ConeReflection.lean) · [Half-ball argument](Claims.md#cone-reflection) |
| Why should a projected domain fill its long space? | In a compact family of fixed long dimension closed under changes of base height, an inclusion-minimal domain is a cone. The reflection lemma then forces fullness. | [Compact family theorem](P21481/CompactFamilyFillsLongSpace.lean) · [Hypotheses and proof](Claims.md#minimal-domains) |

</details>

<details>
<summary><strong>Least dimension, splitting and short sections</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| Which section limits are allowed? | Both the solution index and the ratio of height to threshold must diverge. The resulting family is compact and stable under any change of base height with positive limiting diameter. | [Definition and sequences](P21481/LateFamily.lean) · [Proof guide](Claims.md#late-section-limits) |
| Why does at least one axis disappear? | The volume after diameter normalization tends to zero. All positive sections of the limit span the same subspace. | [Rank drop](P21481/RotatedLateRankDrop.lean) · [Proof guide](Claims.md#dimension-drop) |
| Which equation survives in the smallest dimension? | The projected domain fills the long space. Its density is constant, so the conjugate solves the exact radial measure equation up to a positive factor. | [Theorem](P21481/LeastProjectedEquation.lean) · [Proof guide](Claims.md#the-equation-in-the-long-space) |
| What do all limits of minimum dimension look like? | In dimension $k$, every section is a ball of radius $v^{1/(k+1)}/2$ in its span. The affine volume ratio is $v^{k/(k+1)}$. | [Least-dimension lemma](P21481/LeastDimension.lean) · [Proof guide](Claims.md#least-dimension) |
| How can a short axis stay short? | Once the long axes grow by a factor comparable to $q$ and the determinant grows by at most a constant times $q^k$, the next relative length decays by a power of height for sufficiently large $q$. | [Conditional decay](P21481/SectionAxisDecay.lean) · [Proof guide](Claims.md#propagation-of-the-axis-ratio) |
| Do the long directions stabilize? | Under the one-step growth and determinant estimates and a lower bound on the relative long lengths, the orthogonal projections converge in operator norm to a projection of rank $k$. | [Conditional limit](P21481/SectionPlaneLimit.lean) · [Proof guide](Claims.md#convergence-of-the-long-planes) |
| How much of a late section survives projection? | Once the next relative axis is small, projection onto the first $k$ directions contains a ball centered at zero of radius one quarter of the diameter. | [Uniform estimate](P21481/LateCenteredProjection.lean) · [Proof guide](Claims.md#centered-projections-of-late-sections) |
| Where does the small axis ratio first come from? | Along a sequence approaching a minimum-dimensional limit, the next axis becomes arbitrarily short relative to the first, uniformly over admissible frames. | [Entry estimate](P21481/LateAxisEntry.lean) · [Proof guide](Claims.md#entry-into-the-small-axis-regime) |
| How fast do the long axes grow? | With a sufficiently small next-axis ratio, increasing height by a factor $H$ increases the diameter by at least $H^{1/(k+1)}/2$. Each long axis grows by at least the corresponding factor divided by $4B$. | [Long axes](P21481/UniformLongGrowth.lean) · [Proof guide](Claims.md#growth-of-the-long-axes) |
| How much can the determinant grow? | The volume ratio is at most twice the limiting power of the height ratio. Comparing with inner and outer balls gives a determinant bound with a constant independent of the height ratio. | [Volume](P21481/UniformVolumeGrowth.lean) · [Determinant](P21481/UniformDeterminantGrowth.lean) · [Proof guide](Claims.md#volume-and-determinant-growth) |
| Do the same long directions work at every large height? | With fixed positive volume loss and sufficiently small density error, exactly $k$ axes stay comparable to the diameter. The next relative axis decays by a power and the long planes converge. | [Splitting](P21481/AxisSplitting.lean) · [Proof guide](Claims.md#splitting-on-one-solution) |
| How large is the central slice perpendicular to the limiting plane? | Its volume is comparable to the product of the semiaxes divided by the diameter to the power $k$. | [Comparison](P21481/ShortSliceVolume.lean) · [Proof guide](Claims.md#fixed-short-slices) |
| What suffices for the doubling limit? | It suffices to show that points in the fixed short slice of the doubled section with a fixed normalized interior margin eventually belong to the original section. | [Reduction](P21481/ShortDoublingOfCore.lean) · [Proof guide](Claims.md#contracting-the-short-slice) |
| What would failure of the interior inclusion cost? | A whole ball of slopes would have to come from ranks far from zero in a thin ellipsoid. | [Mass estimate](P21481/CoreFailureMass.lean) · [Proof guide](Claims.md#mass-forced-by-a-missing-point) |
| Does doubling the height enlarge the short slice? | On the fixed plane the ratio of slice volumes tends to one, including when there is only one long axis. | [Doubling](P21481/ShortSliceDoubling.lean) · [Both estimates](P21481/SplitShortSections.lean) · [Proof guide](Claims.md#doubling-on-the-fixed-plane) |
| How much of the doubled slice lies in the original section? | With at least two long axes, the only possible exceptions lie within a shrinking boundary layer in normalized coordinates. | [Rate](P21481/ShortCoreRate.lean) · [Proof guide](Claims.md#a-shrinking-interior-margin) |
| Can the whole section drift in a short direction? | For $k\ge 2$, every projection onto the fixed short plane lies in a single ball, uniformly over all positive heights. | [Short-plane lemma](P21481/ShortPlane.lean) · [Proof guide](Claims.md#uniformly-bounded-projections) |
| What is the shape of the closed slope image? | For $k\ge 2$ it is a cylinder with a compact convex base of nonempty relative interior. | [Cylinder identity](P21481/DualCylinder.lean) · [Proof guide](Claims.md#the-dual-cylinder) |
| What survives after rescaling in the short directions? | On the short plane the rescaled potentials converge locally uniformly to the support function of the base. | [Limit](P21481/ShortSupportLimit.lean) · [Two-scale restriction](P21481/CylinderRestriction.lean) · [Proof guide](Claims.md#the-short-direction-limit) |
| Why must a candidate limit split as a sum? | A long-direction power law and concentration of the limiting Monge–Ampère measure on the long plane force the reverse inequality. | [Splitting](P21481/CylinderLimitSplit.lean) · [Proof guide](Claims.md#why-the-limit-splits) |
| Where does the limiting mass go? | For the exact equation and at least two long directions, the limit measure is the projected radial measure times the original density constant. | [Measure identity](P21481/CylinderLimitMass.lean) · [Application](P21481/CylinderExactSplit.lean) · [Proof guide](Claims.md#mass-on-the-long-plane) |
| What fixes the leading coefficient? | Compute the slope mass over the punctured unit ball in the long plane in two ways. The answer depends on the volume of the short base. | [Coefficient](P21481/CylinderCoefficient.lean) · [Conditional convergence](P21481/CylinderLimitOfProfiles.lean) · [Proof guide](Claims.md#the-two-scale-coefficient) |
| Why is pointwise control enough? | Compactness of the short base controls transverse increments. Convexity then gives local uniform convergence along a further subsequence. | [Compactness](P21481/CylinderSubsequence.lean) · [Reduction](P21481/CylinderLongProfiles.lean) |
| Do two-scale limits exist along subsequences? | Yes, for a split solution with at least two long axes. The section diameter satisfies $a(t)^{k+1}\le Ct$ at large heights. | [Diameter](P21481/SplitDiameterPowerUpper.lean) · [Compactness](P21481/SplitCylinderCompactness.lean) · [Argument](Claims.md#compactness-for-split-solutions) |
| What does a large section look like? | After division by the diameter at height $t$, the section at height $tv$ approaches a ball in the fixed long plane. Its radius is $v^{1/(k+1)}/2$. | [Limit theorem](P21481/SplitChartLimit.lean) · [Argument](Claims.md#round-sections-at-infinity) |
| How do the two scales interact? | The limit is the sum of a power on the long plane and the support function of the transverse body. Its coefficient is fixed by the projected mass. | [Theorem](P21481/CylinderCorollary.lean) · [Proof guide](Claims.md#two-scales-from-round-sections) |
| Does the choice of axes affect the limiting plane? | A cylinder with compact nonempty base determines its own long plane. The sphere maximum has a positive leading coefficient given by the same cylinder. | [Uniqueness](P21481/CylinderPlaneUnique.lean) · [Growth](P21481/GrowthProfileOfCylinder.lean) |
| Where do the finite-domain solutions come from? | The radial model supplies the measure, including at zero. Uniqueness transfers every orthogonal symmetry of the domain to the solution. | [Argument](Claims.md#solving-on-a-centered-domain) · [Lean](P21481/CenteredRadialDirichlet.lean) |
| Why is the potential larger along the shorter axis? | At a fixed distance from zero the value increases with the length of the projection onto the first block. | [Comparison proof](Claims.md#axial-order-on-ellipsoids) · [Lean](P21481/EllipsoidDirichletOrder.lean) |
| How large is a section? | The product of its volume and singular mass is comparable to the height raised to dimension $d$, up to the outer level. | [Argument](Claims.md#the-section-volume-product) · [Lean](P21481/FastSectionProduct.lean) |
| Can a half-height section approach the outer boundary? | A single dilation factor greater than one sends each half-height section strictly inside its full-height section. | [Packing proof](Claims.md#uniform-section-contraction) · [Lean](P21481/UniformFastContraction.lean) |
| Can the ratio be tuned to two? | Yes. It starts at one on a ball, exceeds two on long ellipsoids and varies continuously. | [Argument](Claims.md#continuity-and-the-entire-solution) · [Lean](P21481/OrderedEntireSolution.lean) |
| Why is the ratio two useful? | At level one it supplies both a common inner ball and a uniform bound on the first crossing. | [Argument](Claims.md#uniform-bounds-at-level-one) · [Lean](P21481/EntireOfTunedSections.lean) |
| Why does exhaustion produce a limit? | Contraction expands an inner ball at each doubling of the height. This gives local compactness. | [Argument](Claims.md#compactness-on-expanding-domains) · [Lean](P21481/OrderedExhaustionLimit.lean) |
| Does the limit satisfy the equation? | Test the equation inside a fixed ball, then increase the radius. No boundary mass is needed. | [Argument](Claims.md#passing-the-equation-to-the-limit) · [Lean](P21481/EntireOfOrderedDomains.lean) |
| Which block grows faster? | Symmetry and axial order select the first block once a proper nonzero profile is known. | [Proof guide](Claims.md#selecting-the-fast-block) · [Two-sided bounds](P21481/OrderedFastGrowth.lean) |

</details>

<details>
<summary><strong>Linearization and interior estimates</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| Can a linearized solution grow at the radial rate at both ends? | Only the zero solution satisfies the bound on the punctured space. The critical exponent is excluded for every spherical harmonic degree. | [Modes lemma](P21481/ModesLemma.lean) · [Euler equation](P21481/HarmonicModeVanish.lean) |
| How close is the local replacement? | On a smaller ball the error after removing an affine term is at most $Cεr^2$. The scaled sum of the first three sup norms of $V-W$ is bounded by $C(E+εr^2)$. | [Full lemma](P21481/ReplacementSupremum.lean) · [Pointwise version](P21481/ReplacementLemma.lean) · [Proof guide](Claims.md#derivative-estimates) |
| How does a linear value bound control all slopes? | On the unit sphere, iteratively subtract affine functions until the radius is at most $ε$. Homogeneity transfers the bound to each nonzero point. | [All slopes](P21481/LinearSlopesOfValue.lean) · [Sphere estimate](P21481/SphereSlopesOfValue.lean) |
| What would failure of the value estimate imply? | The normalized errors stay above $1/2$ somewhere on the unit sphere. No locally uniform subsequential limit can solve the linearized equation. | [Contradiction argument](Claims.md#normalized-errors) · [Lean theorem](P21481/FailureWithoutLinearLimit.lean) |
| Can we extract such a limit? | Yes. Supporting slopes give equicontinuity away from zero. The growth estimate controls the origin. | [Compactness](P21481/NormalizedErrorCompact.lean) · [Application](P21481/NonlinearLimitOfValueFailure.lean) |
| Which equation must the limit satisfy? | At each point, local convergence of replacement Hessians gives the polar equation used by the modes lemma. | [Polar equation](Claims.md#the-polar-equation) · [Lean theorem](P21481/RadialSolutionOfLocalReplacements.lean) |
| What follows when the height functional stays bounded away from zero? | For unit density parameter, the potential and every supporting slope satisfy the linear estimate, uniformly over all nonzero points. | [High branch](P21481/HighBranchLinear.lean) · [Second derivative compactness](Claims.md#second-derivative-compactness) |
| Which section is used for interior regularity? | A single affine change of coordinates puts the zero boundary domain between the unit ball and the ball of radius $3/2$. Both the map and its inverse have uniform bounds after scaling by the radius. | [Normalized replacement](P21481/NormalizedAnnularReplacement.lean) · [Ellipsoid model](P21481/AnnularEllipsoidModel.lean) |
| What is the density on that section? | Away from zero, the model has density $ρ(y)=‖y‖^{1-d}/(dω)$, where $ω$ is the unit ball volume. The functions $ρ(x+L^{-1}z)$ have common positive lower bounds, upper bounds and Lipschitz constants. | [Model measure](P21481/ModelRadialMass.lean) · [Normalized equation](P21481/NormalizedReplacementEquation.lean) |
| How large is the regular region? | A ball of radius $cr$ maps into the normalized half-ball, where the Hessian is uniformly bounded and Hölder continuous with exponent $1/2$. | [Regular replacement](P21481/RegularAnnularReplacement.lean) · [Return to original coordinates](P21481/SectionPullbackTwice.lean) |
| What bounds survive in the original coordinates? | The replacement has the exact radial measure and value error at most $4Aεr^2$. Its Hessian is uniformly bounded and its oscillation between $y$ and $z$ is at most $M\sqrt{‖y-z‖/r}$. | [Replacement on the smaller ball](P21481/AnnularHessianReplacement.lean) · [Hessian estimates](P21481/SectionHessianBounds.lean) |
| Does the replacement solve the equation pointwise? | Yes. The Hessians of the replacement and radial model have equal determinants at every point of the smaller ball. The replacement is uniformly elliptic there. | [Elliptic replacement](P21481/EllipticAnnularReplacement.lean) · [From density to ellipticity](P21481/EllipticOfDensity.lean) |
| Why does equal determinant give a linear equation? | Average the differential of the determinant over the segment joining the two operators. The resulting functional annihilates their difference and inherits uniform ellipticity and Hölder bounds. | [Linearization](P21481/DeterminantLinearization.lean) · [Rank-one test](P21481/MeanCofactorLower.lean) |

</details>

<details>
<summary><strong>Rigidity, variance and second derivatives</strong></summary>

| Question | Result | Where to read |
|---|---|---|
| What do the original sections look like? | Divide by the diameter at height 1. The limit has unit diameter there and convergence is locally uniform in positive height. If the functional ratios tend to 1 at every integer power of two, the limiting sections satisfy $C(v)=v^β C(1)$. With the projected equation and equality case, the limit is a centered ball of radius $v^β/2$. | [Diameter normalization](P21481/PhysicalLimit.lean) · [Round sections](P21481/DyadicRoundSections.lean) |
| How does the radius change under scalar normalization? | Along a full-rank sequence of affine views the longest scale divided by $t_i^β$ has a positive limit. The scalar sections converge locally uniformly in positive height to balls of radius $r v^β$ for some $r>0$. The original measure bounds give $r=q_d$ and convergence of the functional to the two integrals for the round sections. | [Scale limit](P21481/PlateauScale.lean) · [Hausdorff convergence](P21481/ScalarRoundLimit.lean) · [Radius and functional](P21481/ScalarSectionLimits.lean) |
| How do sections control the potential? | On bounded rank sets, a large height excludes the tail. Replacing smaller heights by $δ$ costs at most $δ$. Uniform Hausdorff convergence on the remaining compact interval gives local uniform convergence to the potential with the limiting round sections. | [Comparison](P21481/PotentialComparison.lean) · [Convergence](P21481/RoundPotentialLimit.lean) · [Radial limit and functional](P21481/ScalarPlateauLimits.lean) |
| What is the projected height on a plateau? | On the interior of the union of positive dilates of the unit section $K$, the height is the Minkowski functional of $K$ raised to $1/β$. This allows the origin to lie on the boundary. | [Gauge formula](P21481/DyadicGauge.lean) · [Domain](P21481/PlateauDomain.lean) |
| How does a transported pair determine the contact point? | For almost every transported pair, the radial projection of the source point is the gradient of the support function. The support value is positive and determines both the target radius and the gauge gradient. | [Almost everywhere](P21481/HomogeneousPairAE.lean) · [Pointwise](P21481/HomogeneousPair.lean) · [Euler identity](P21481/GaugePowerEuler.lean) |
| Which dimension determines the radial density? | In gauge radius and target direction, the density is proportional to $ρ^{d-1}/h(θ)$, even if only $k$ directions survive. The support value is positive almost everywhere on the sphere. Finite mass of the unit section gives a finite integral of its reciprocal. | [Joint law](P21481/JointRadialLaw.lean) · [Positivity](P21481/SupportPositiveSphereAE.lean) · [Finiteness](P21481/ReciprocalSupportFinite.lean) |
| Why does the rank-one correction disappear? | The derivative of radial projection kills the contact direction. For each $b>1$, the trace factor is $h/(bρ^b)$ and the cutoff cross term vanishes almost everywhere. | [Trace and cutoff identities](P21481/AngularTraceAE.lean) · [Change of power](P21481/GaugePowerHessian.lean) |
| How large can the integrated trace be? | For every compact body, $\int \mathrm{tr}(D^2h) \le (k-1)\int h$ on the sphere. The proof averages finite rotations and applies Fatou’s lemma. | [Spherical bound](P21481/IntegralSupportTrace.lean) · [Finite differences](P21481/SpinGap.lean) |
| What forces equality of dimensions? | Given the variance lower bound and integrability, a nonnegative square forces $k=d$. Its vanishing makes the tangential component constant, hence zero. | [Conditional comparison](P21481/RadialContactOfVariance.lean) · [Square identity](P21481/AngularSquareSplit.lean) |
| When must the body be round? | For a convex body containing zero, if the gradient of the gauge power transports a positive log-concave weight to the radial law, then $k=d$ and the body is a ball centered at zero. The origin may initially lie on the boundary. | [Ball lemma](P21481/BallLemma.lean) · [Gauge domain](P21481/GaugeDomain.lean) · [Closed epigraph](P21481/GaugeEpigraph.lean) |
| How is nonsmooth variance controlled? | Scalar Brascamp–Lieb on the whole space yields the open-domain vector inequality centered at the probability mean for any finite-dimensional real inner product target. The proof passes through localization, smoothing, quadratic regularization and exhaustion. | [Proof](P21481/VectorVarianceLemma.lean) · [Literature input](Claims.md#scalar-brascamp-lieb) · [Localization](Claims.md#localization-by-a-distance-penalty) |
| Where does $1/(d-b)$ come from? | Integrating the radial powers against the exponential weight gives two Gamma values one step apart. Their ratio gives the mean of $1/(bρ^b)$ for $0<b<d$. | [Radial integrals](P21481/GaugeMassIntegral.lean) · [Position variance](P21481/JointPositionVariance.lean) · [Trace energy](P21481/JointTraceEnergy.lean) |
| How is the position test regularized near the origin? | Divide the position vector by $ρ+η$ for $η>0$. Every test lies in the same compact body. The extra radial energy tends to zero for $1<b<d$. | [Admissibility](P21481/SoftPositionTest.lean) · [Energy identity](P21481/SoftPositionEnergyAE.lean) · [Limit](P21481/SoftPositionLimit.lean) |
| Must the centers converge to the same point? | No. A compactness argument gives one subsequential center for each exponent. A single angular least-squares minimizer does at least as well for every exponent. | [Reduction with arbitrary centers](P21481/HomogeneousBallOfFreeCenters.lean) · [Minimum](P21481/AngularMinimum.lean) |
| Why are the two Hessians inverses? | The quadratic remainder controls every nearby supporting slope. Applying these estimates to a convex function and its conjugate proves that both Hessians are positive definite and mutually inverse at almost every transported pair. | [Proof](P21481/InverseHessiansAE.lean) · [Slope estimate](P21481/SecondExpansionSlopes.lean) · [Literature input](P21481/AlexandrovExpansion.lean) |
| Does the support Hessian exist on the sphere? | In almost every direction the Euclidean Hessian exists, is positive semidefinite and annihilates the radial vector. The gradient is a contact point of the body. | [Sphere theorem](P21481/SupportHessianSphere.lean) · [Transfer along rays](P21481/SecondExpansionOnRay.lean) |
| How does the support Hessian determine the inverse? | At almost every transported pair the inverse is the support Hessian plus the rank-one term $Y ⊗ Y/(dh)$, both scaled by $ρ/r$. The proof differentiates a choice of contact points. | [Angular inverse](P21481/AngularInverseAE.lean) · [Dual formula for positive support](P21481/HomogeneousConjugateValue.lean) |

</details>

## What is assumed?

Phase 1 treats earlier literature as explicit hypotheses. The transport results start with a convex potential and its gradient pushforward as supplied by McCann. The full-support extension uses Figalli's differentiability away from zero. The range proof uses the decomposition direction of Rockafellar's sum rule. The weight estimate uses Brunn–Minkowski on open sets of finite measure. The second-order argument takes Alexandrov’s almost everywhere quadratic approximation theorem as input. The variance proof uses the scalar whole-space Brascamp–Lieb inequality. The modes lemma uses [classical spherical harmonic separation](Claims.md#spherical-harmonics). The replacement argument invokes [Dirichlet existence and comparison](Claims.md#local-replacement), [interior regularity](Claims.md#interior-regularity) and [linear Schauder estimates](Claims.md#derivative-estimates), including the [Hessian Hölder bound](Claims.md#second-derivative-compactness). The exhaustion uses [fixed-measure stability on an open ball](Claims.md#passing-the-equation-to-the-limit). The cylinder argument uses [weak continuity of Alexandrov measures](Claims.md#alexandrov-weak-continuity). See [precise inputs and uses](Claims.md#phase-1).

## Checking the proofs

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib](lakefile.toml). With Lean installed, run the following in the repository root.

```sh
lake exe cache get
lake build
```

[Root imports](P21481.lean) · [Axiom report](verification/ordered-entire-axioms.txt) · [Source checksums](verification/ordered-entire.sha256) · [Verification history](ROADMAP.md)

The reports record dependencies of checked Lean declarations. The [statement inventory](Claims.md) tracks correspondence with the paper separately.

[Development history](HISTORY.md) · [Back to the proof guide](#a-guide-to-the-mathematics)
