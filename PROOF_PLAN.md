# Proof plan for the full manuscript

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Overview](README.md) · [Theorem guide](GUIDE.md) · [Statement inventory and assumptions](Claims.md)

Phase 1 covers the paper's new proofs. Theorems from earlier literature may appear as explicit hypotheses with the precise source and the place where they are used. Each theorem, proposition, lemma and corollary belongs to one step below. The final review also covers the numbered remark and unnumbered arguments. Steps are mathematical milestones, not equal units of effort.

| Step | Mathematical objective and completion criterion | Paper labels | State |
|---|---|---|---|
| 1 | Normalize sections, control mass and compression, count long axes and prove the sharp local estimates. | lem:exposed lem:normal-mass lem:compression lem:long th:local | Proved |
| 2 | Bound the contact dimension and identify restricted dual contact sets. | th:dimension lem:contact | Proved in phase 1 |
| 3 | Identify quantile regions, prove median uniqueness and characterize the range. Include all admissible normal dimensions and cone shapes. | lem:regions th:unique th:range th:cone-shape | Proved in phase 1 |
| 4 | Control the inverse scale and construct a single homeomorphism for all contours. | cor:inverse cor:contours | Proved in phase 1 |
| 5 | [Ray example checked](RAY.md). Prove the tube mass bounds, optimize the flatness exponent, prove sharpness and the quadratic separation criterion. | pr:ray pr:flat | Proved in phase 1 |
| 6 | Compare the two descriptions of dual sections. Prove the cutoff estimate and pass to the height limit. | lem:views lem:cutoff pr:height-limit | Proved for the selected views. See [monotonicity and rigidity](P21481/HeightLimit.lean) |
| 7 | Derive the projected law, identify plateaus, establish the variance and ball estimates and propagate the gap. | pr:project lem:plateau lem:bl lem:ball lem:propagation | Proved in phase 1 · [Proof links](#step-7) |
| 8 | Prove replacement and mode estimates, preliminary stability, cone reflection, the spectral bound and splitting. | lem:replacement lem:modes cor:preliminary lem:reflection lem:least pr:split | Proved in phase 1 · [Proof links](#step-8) |
| 9 | Control short planes and cylindrical profiles. Include fast growth, uniqueness of the limiting subspace, radial rigidity and realization of every exponent. | lem:short-plane cor:cylinder pr:fast th:liouville | Proved in phase 1 · [Proof links](#step-9) |
| 10 | Prove the planar Green estimate and logarithmic balance, then deduce the transverse and full planar asymptotics. | lem:plane-green cor:planar-transverse th:planar | Proved in phase 1 · [Proof links](#step-10) |
| 11 | Prove the tangent and contrast statements and deduce oscillation with the original quantifiers. | th:tangent th:contrast cor:oscillation | [Tangent theorem](Claims.md#the-tangent-at-the-median) proved in phase 1. [Small density contrast](Claims.md#small-density-contrast) proved in phase 1. [Oscillation corollary](Claims.md#vanishing-lower-mean-oscillation) proved in phase 1. |
| 12 | Compare Lean types against the manuscript, including unnumbered deductions, constants, examples and endpoint cases. Verify literature inputs, rebuild from pinned sources, inspect dependencies and publish the final report. | All statements | [Source and declaration index](CORRESPONDENCE.md) checked. [Clean rebuild and audit](verification/STEP12.md) passed. [Thin cylinder](P21481/ThinExample.lean) proved. [Cut divergence](P21481/CutGrowth.lean) proved. [Modified ray and exterior measure](P21481/RayContinuation.lean) proved. Phase 1 complete. |

## Order of work

Steps 1–4 supply the local geometry and transport results for step 5. Steps 6–9 form the main classification argument. The planar and tangent results are separate checks after the relevant classification estimates are available. For each step, verify intermediate lemmas independently where possible, then compile the combined theorem and inspect its hypotheses before changing the inventory.

A step closes only when the stated conclusion follows under the paper's hypotheses and documented prior results. The last step must flag any assumption that reproduces an original assertion of this paper. Further formalization of the cited literature is tracked separately from phase 1.

### Step 7

**Projection and propagation**

[Projected equation](P21481/ProjectedEquation.lean) proved in phase 1. The [plateau lemma](P21481/PlateauLemma.lean) is proved in phase 1. [Propagation in height](P21481/PropagationInHeight.lean) is proved in both directions in phase 1. The [dyadic argument](P21481/DyadicRoundSections.lean) gives round sections after diameter normalization under the projected hypotheses. The [gauge formula](P21481/DyadicGauge.lean) holds on the open domain. The [joint radial law](P21481/JointRadialLaw.lean) is proved. The [inverse identity](P21481/InverseHessiansAE.lean) follows from Alexandrov’s theorem. The [angular inverse formula](P21481/AngularInverseAE.lean) is proved. The [trace and cutoff formulas](P21481/AngularTraceAE.lean) hold almost everywhere. The [spherical trace bound](P21481/SupportSphericalTrace.lean) gives the upper bound in (angular). The [weighted variance is integrable](P21481/AngularVarianceIntegrable.lean). The [position test reduction](P21481/HomogeneousBallOfPosition.lean) includes the radial integration and the limit as the exponent decreases to one. The [regularized position tests](P21481/SoftPositionTest.lean) are admissible. The [compactness and minimization argument](P21481/HomogeneousBallOfFreeCenters.lean) removes the common center hypothesis. The [projected ball reduction](P21481/ProjectedBallOfWeightedVariance.lean) derives the estimates from [WeightedVarianceBound](P21481/WeightedVarianceBound.lean). The [regularization argument](P21481/WeightedVarianceOfRegularized.lean) reduces this to [a compact estimate](P21481/RegularizedVarianceBound.lean). [Mollifying the potentials](P21481/WeightedVarianceOfSmoothCompact.lean) leaves [the smooth compact estimate](P21481/SmoothCompactVariance.lean). [Localization](P21481/WeightedVarianceOfSmoothGlobal.lean) reduces it to [the whole-space estimate](P21481/SmoothGlobalVariance.lean), [proved from scalar Brascamp–Lieb](P21481/WeightedVarianceOfScalar.lean). The [variance lemma](P21481/VectorVarianceLemma.lean) is proved at the mean for arbitrary finite-dimensional targets. The [ball lemma](P21481/BallLemma.lean) is proved for all the stated weights. [Scalar normalization](P21481/ScalarRoundLimit.lean) preserves local uniform convergence and the [radius and functional limits](P21481/ScalarSectionLimits.lean) follow from the original measure bounds given round scalar limits. The [scalar plateau theorem](P21481/ScalarPlateauLimits.lean) identifies the potential and functional given locally uniform round section limits.

### Step 8

**Rigidity and splitting**

[Modes lemma](P21481/ModesLemma.lean) proved in phase 1. [Replacement lemma](P21481/ReplacementSupremum.lean) proved in phase 1. Proved [preliminary rigidity](P21481/PreliminaryRigidity.lean) for every positive density parameter. Proved [cone reflection](P21481/ConeReflection.lean). Derived the [exact equation in the long space](P21481/LeastProjectedEquation.lean). Proved [both power laws in every minimum dimension](P21481/LeastDimension.lean). Proved [splitting](P21481/AxisSplitting.lean) for a fixed positive loss exponent.

### Step 9

**Growth and classification**

Proved in phase 1. [Dichotomy](P21481/Liouville.lean) · [Cylinders](P21481/CylinderOfLiouville.lean) · [Radial model](P21481/ExactDensity.lean) · [Proper planes](P21481/RealizeFastDensity.lean)

### Step 10

**The planar equation**

[Transverse growth](Claims.md#growth-perpendicular-to-the-limiting-line) proved. [Absolute Hessian determinant](Claims.md#the-equation-away-from-zero) proved off zero. [Green identity](Claims.md#the-planar-green-identity) proved in phase 1. [Low-height model](Claims.md#the-low-height-model) proved under the normalized slope bound. [Convolution error](Claims.md#restoring-the-convolved-kernel) controlled. [Near flux](Claims.md#the-nonlinear-flux-below-the-splitting-height) reduced to [axial data](Claims.md#eliminating-the-transverse-slope-hypothesis). [Moment positivity](Claims.md#why-the-axial-moment-is-positive) proved. [Low heights from the profile](Claims.md#the-low-height-term-from-the-profile) proved. [Smoothed moments](Claims.md#comparing-the-two-kernel-scales) compared. [Weighted integrals](Claims.md#adding-the-height-integrals) combined. [Reference kernel](Claims.md#subtracting-the-reference-kernel) subtracted. [Horizontal nonlinear error](Claims.md#linearizing-the-flux) bounded under a growth hypothesis. [Integrated from the profile](Claims.md#integrating-the-nonlinear-error). [Common coordinates and reference flux](Claims.md#one-inverse-map-for-all-kernels) proved. [Logarithmic balance](Claims.md#the-logarithmic-balance) proved for entire solutions. [Moment limit](Claims.md#from-the-balance-to-a-limit) proved using [section geometry](Claims.md#the-axial-lower-bound-from-sections). [Planar theorem](Claims.md#the-planar-logarithmic-asymptotic) proved. [Transverse corollary](Claims.md#the-transverse-length) proved in phase 1.
