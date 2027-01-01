# Verification log · [arXiv:2612.45031](https://arxiv.org/abs/2612.45031)
2026-12-28. Open. Local regularity requires localization, singleton, dual sections and diameter estimates. Independent growth and rigidity arguments feed the global classification. Transport uses the local theorem and contact dimension. Track all statements and audit dependencies before claiming completion.
2026-12-28. Local.lean verifies the conditional dual-to-primal estimates including x=0. Next remove the product cutoff by a local slope bound.
2026-12-28. Independent rebuild of Local, Cutoff, Regions, Ray and root passed. Checked 24 theorem dependencies against standard axioms. Next: diameter, contact disk, specialization of the region lemma.
2026-12-28. Seven modules rebuilt in a clean output directory and 34 theorems checked (standard axioms only). The diameter proof uses the plain slope image, without a convexity assumption on that image. Still need measure comparison to imply the section estimate.
2026-12-29. Rebuilt twelve modules (61 theorem checks), then checked Comparison and the complete import file. The main remaining local input is control of normalized conjugate sections.
2026-12-29. Local theorem reduced to SectionEstimate. Dependency-ordered rebuild of 14 modules and root, 64 theorem audits in 26.2 seconds. Next: the zero section and height distribution.
2026-12-29. Seventeen modules cleanly rebuilt in 25.82 s, including all 79 theorem audits. Inverse additionally compiled and integrated. Boundary contribution now proved without chord integration. Need the interior slab and reciprocal estimates.
2026-12-29. Rebuilt 22 modules and root from scratch with 96 standard axiom checks in 26.31 s. Next combine the segment bounds with a dyadic potential increment.
2026-12-29. unit_singleton proved on the closed unit ball. Independent clean rebuild of 32 modules and root with 122 theorem audits passed in 38.69 seconds. Next lift to arbitrary neighborhoods and obtain differentiability before quantitative estimates.
2026-12-29. central_differentiability from ComparableMA, open domain and convexity. 36 modules and root rebuilt in a fresh directory, 136 theorem audits in 49.69 s. Remaining local target: quantitative positive-height section bound.
2026-12-29. Added a reproducible source manifest and axiom report for the differentiability milestone. Static checks passed on the exact snapshot, including rejection of mismatched theorem names, nonstandard axioms, missing or duplicate reports and a missing module. Full Lake execution of the script remains to be tested.

2026-12-29. Verification blocked by memory and disk pressure during two additional leanchecker runs. At 00:37 CST, 864 MiB available and 92 percent full I/O pressure over 60 seconds. No successful replay claimed. Six additional modules await verification. Keep the existing verified snapshot intact. Check work/STATUS.md and work/transport-run before any new build.

2026-12-29. After recovery a guarded Conjugate trial with the full Mathlib dependency hit sustained I/O waits at the 6 GiB soft limit. Stopped with authorization. Keep compilation isolated, with health checks, exclusive lock, 7 GiB maximum and no swap. AxisCounts compiled with focused imports (770 MiB peak), all five axiom reports checked. This is an incremental result. The expanded root has not been rebuilt. No checker replay claimed.

2026-12-29. Focused imports across the project. Recompiled 46 modules and root under the guard with a 6 GiB soft limit, 7 GiB hard limit and no swap. Six concurrent successful compilations peaked at 1975 MiB. All 165 public theorem reports passed (verification/median-axioms.txt). Median uniqueness proved under local density bounds given the transport selection. The original open convex support hypothesis still requires a separate argument. The quantitative section bound remains open. No independent kernel replay.

2026-12-29. ConvexSupport and ConvexMedian establish full local comparison and median uniqueness in the convex support case given the transport selection. All 48 modules, root and 170 theorem reports passed with focused imports. Next target is the positive-height estimate in the sharp diameter rate. Transport existence and global homeomorphism remain open.

2026-12-29. Level test, polar inclusion, uniform zero-cone estimate and shortest axis growth under polar interior and strip assumptions. Verified 52 modules plus root and 177 theorem reports in verification/width-axioms.txt. Next derive polar interior and obtain normalized measure estimates.

2026-12-29. Derive extremality at zero and reduce polar interior to localization. See verification/extreme-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Connect exposed points to the shortest axis and verify tilt bounds. See verification/exposure-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove interior localization by packing translated polar patches. See verification/packing-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove uniform section width from the singular measure comparison. See verification/radial-width-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove one-sided localization including boundary contact. See verification/one-sided-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove uniform two-sided mass bounds for normalized sections. See verification/normal-mass-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Identify the Cartesian and angular representations on Borel sets. See verification/polar-identity-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the sharp John ellipsoid inclusions in finite dimensions. See verification/john-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct paired section coordinates and prove the uniform shortest-axis and mass bounds. See verification/john-mass-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct principal frames and bound the shortest axis of small sections. See verification/section-spectrum-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Extract a proper limiting rank split from critical diameter blow-up. See verification/axis-split-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Select record heights and reduce local regularity to two estimates on one sequence. See verification/record-heights-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Derive the compression power inequality from a comparison region. See verification/compression-region-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct the stopping height and open cone comparison region. See verification/stopping-cone-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Control the stopping height relative to every short axis. See verification/stopping-limit-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct the shear and prove determinant, contraction and potential estimates. See verification/shear-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the compression lemma on the common blow-up sequence. See verification/compression-lemma-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Bound long coordinates and localize slopes in dilated sections. See verification/tube-slopes-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove concentration on the long subspace by packing disjoint bands. See verification/angular-concentration-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the uniform angular cap lower bound in paired coordinates. See verification/angular-cap-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove volume growth for the dilated sections. See verification/section-volume-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Bound the central short fiber by eight times the dimension. See verification/central-fiber-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct a bounded support direction and prove the strip volume bound. See verification/bounded-direction-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the long-axis lemma and the local regularity theorem. See verification/local-regularity-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove both median scale estimates from the gradient transport law. See verification/median-rates-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove uniqueness of the rank at every interior target point. See verification/interior-ranks-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Extend the quantile homeomorphism through rank zero. See verification/full-support-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the contact lemma and identify the exact image of the rank map. See verification/rank-image-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct the two homeomorphisms for general convex supports. See verification/range-topology-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the strict dimension bound for the entire zero cone. See verification/global-dimension-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the local contact dimension theorem and normal cone bound. See verification/contact-dimension-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove both inverse scale estimates in dimensions two and three. See verification/inverse-scale-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Derive the probability and transport law from an inverse potential. See verification/inverse-construction-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Realize the zero-dimensional median normal cone on the centered ball. See verification/ball-realization-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the exact Hessian determinant and smooth density bounds for the missing radius. See verification/ray-density-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove strict convexity and boundedness of the missing radius domain. See verification/ray-shape-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Realize a missing radius and a one-dimensional median normal cone in every dimension at least four. See verification/ray-realization-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the section polar formula and transport reduction for higher-dimensional normal cones. See verification/section-transport-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Differentiate the angular integral and prove the cone gradient and sublevel estimates. See verification/cone-calculus-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Derive strict cone geometry and smooth density from the angular estimates. See verification/cone-shape-reduction-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Derive both cone power concavity claims from directional estimates. See verification/power-lines-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove simultaneous small parameter concavity from compact and collar data. See verification/cone-powers-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Bound the angular integral and its directional gradient by radial integration. See verification/angular-gradient-bound-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Derive cone collar inequalities from the quantitative gradient expansion. See verification/edge-expansion-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Select a uniform collar from the smooth scaled gradient extension. See verification/cone-extension-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Resolve the radial edge integral by a smooth tail primitive. See verification/angular-tail-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct the scaled gradient extension and prove both cone power inequalities. See verification/kernel-powers-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Construct the smooth cone kernel and reduce realization to density estimates. See verification/cone-kernel-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Derive the squared gauge bounds from section geometry including intervals. See verification/curved-section-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove both angular estimates for curved sections and intervals. See verification/angular-bounds-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Control the scaled angular size up to the edge. See verification/angular-size-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Reduce curved realization to the Jacobian determinant comparison. See verification/cone-rank-scale-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Compute the angular model determinant and control its normal coefficient. See verification/angular-model-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Transfer quadratic form bounds to the angular Hessian determinant. See verification/angular-hessian-det-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the full cone Hessian estimate including the mixed term. See verification/cone-hessian-energy-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Compute the full comparison determinant in sheared cone coordinates. See verification/cone-model-det-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the prescribed normal cone theorem for all admissible sections. See verification/prescribed-cone-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove all admissible normal dimensions and assemble the range theorem. See verification/distribution-range-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Identify all contour frontiers and their exact boundary intersections. See verification/contour-frontiers-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Collapse the normal directions by a continuous sphere surjection. See verification/sphere-collapse-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the boundary closed ball conclusion and simultaneous contour images. See verification/tangent-contour-images-axioms.txt and HISTORY.md for assumptions and remaining steps.

2026-12-29. Prove the global homeomorphism for all boundary contours. See verification/boundary-contours-axioms.txt and HISTORY.md for assumptions and remaining steps.
2026-12-31. See README.md for the mathematical guide and PROOF_PLAN.md for the 12 steps covering all 39 labels. Earlier development notes remain in HISTORY.md.
2026-12-31. Ray example checked against ray.tex. RAY.md identifies the potential, Jacobian sign, density normalization, regularity, support, median and exact range in the existing verified development.
2026-12-31. FlatProjection and FlatSegment passed individual Lean checks with empty diagnostics. See verification/flat-geometry.txt. Pending root integration and the remaining mass and exponent arguments for pr:flat.
2026-12-31. Step 5 complete in phase 1. Sharp support flatness and the quadratic separation criterion. Guarded root and axiom checks passed for 535 modules and 923 theorems. See verification/support-flatness-axioms.txt and verification/support-flatness.sha256.
2026-12-31. Step 6 in progress. Affine section convergence proved. Guarded root check and axiom audit passed for 542 modules and 936 theorems. See verification/affine-sections-axioms.txt and verification/affine-sections.sha256.
2026-12-31. Step 6 in progress. Joint extraction from the entire mass law and volume bounds. Guarded root and axiom checks passed for 553 modules and 948 theorems. See verification/view-mass-axioms.txt and verification/view-mass.sha256.
2026-12-31. Step 6 in progress. Projection identities, error transfer, null shells and dominated test and moment limits. Guarded root and axiom checks passed for 560 modules and 956 theorems. See verification/projected-tests-axioms.txt and verification/projected-tests.sha256.
2026-12-31. Step 6. Rank at least two gives finite cylinder mass. Fixed input principal frames give domination. Guarded root and axiom checks passed for 567 modules and 963 theorems. See verification/higher-rank-axioms.txt and verification/higher-rank.sha256.
2026-12-31. Step 6. Principal-coordinate projected test limit in rank at least two and open-set support criterion. Guarded root and axiom checks passed for 571 modules and 967 theorems. See verification/principal-limit-axioms.txt and verification/principal-limit.sha256.
2026-12-31. Step 6. Higher rank projected law with moving frames and a.e. continuous tests. Guarded root and axiom checks passed for 582 modules and 979 theorems. See verification/moving-frames-axioms.txt and verification/moving-frames.sha256.
2026-12-31. Step 6. Rank one line concentration and central symmetry of the projected radial law. Guarded root and axiom checks passed for 594 modules and 992 theorems. See verification/pole-concentration-axioms.txt and verification/pole-concentration.sha256.
2026-12-31. Step 6. Two-pole test limit under the original relative error bounds. Guarded root and axiom checks passed for 615 modules and 1015 theorems. See verification/two-pole-axioms.txt and verification/two-pole.sha256.
2026-12-31. Step 6. JointViewLimit assembles uniform estimates, section limits and both rank cases on one subsequence. Guarded root and axiom checks passed for 617 modules and 1017 theorems. See verification/joint-view-axioms.txt and verification/joint-view.sha256.
2026-12-31. Step 6. IntrinsicViewLaw identifies the higher rank radial image in intrinsic coordinates. Guarded root and axiom checks passed for 633 modules and 1034 theorems. See verification/intrinsic-view-axioms.txt and verification/intrinsic-view.sha256.
2026-12-31. Step 6. Affine views lemma proved, including the self-adjoint limit and full angular support. Guarded root and axiom checks passed for 650 modules and 1052 theorems. See verification/views-axioms.txt and verification/views.sha256. Next is the height cutoff.
2026-12-31. Step 6. Secant comparison and open regions for the cutoff lemma. Guarded root and axiom checks passed for 657 modules and 1060 theorems. See verification/height-secants-axioms.txt and verification/height-secants.sha256.
2026-12-31. Step 6. Strict comparisons survive on fixed neighborhoods. Guarded root and axiom checks passed for 665 modules and 1069 theorems. See verification/stable-secants-axioms.txt and verification/stable-secants.sha256.
2026-12-31. Step 6. Support monotonicity, concavity and radius comparison including infinite radius. Guarded root and axiom checks passed for 671 modules and 1075 theorems. See verification/limit-radius-axioms.txt and verification/limit-radius.sha256.
2026-12-31. Step 6. Polar integral reduction and mass formula conditional on regional bounds and setwise continuity. Guarded root and axiom checks passed for 680 modules and 1086 theorems. See verification/cut-regions-axioms.txt and verification/cut-regions.sha256.
2026-12-31. Step 6. Nested limit sections, setwise right continuity and exact second moment under regional bounds. Guarded root and axiom checks passed for 687 modules and 1094 theorems. See verification/cut-moment-axioms.txt and verification/cut-moment.sha256.
2026-12-31. Step 6. Regional measure inequalities from compact test convergence and slope-image identities. Guarded root and axiom checks passed for 694 modules and 1102 theorems. See verification/cut-tests-axioms.txt and verification/cut-tests.sha256.
2026-12-31. Step 6. Entire conjugate gradient realization of slope mass on each section. Guarded root and axiom checks passed for 700 modules and 1110 theorems. See verification/section-inverse-axioms.txt and verification/section-inverse.sha256.
2026-12-31. Step 6. Moving section tests and moment transfer. Guarded root and axiom checks passed for 707 modules and 1118 theorems. See verification/moving-sections-axioms.txt and verification/moving-sections.sha256.
2026-12-31. Step 6. Limit height, almost everywhere gradient convergence and the cutoff integral identity. Guarded root and axiom checks passed for 716 modules and 1129 theorems. See verification/limit-gradient-axioms.txt and verification/limit-gradient.sha256.
2026-12-31. Step 6. Cutoff lemma proved including a finite second moment by discrete chord variation. Guarded root and axiom checks passed for 728 modules and 1145 theorems. See verification/cutoff-axioms.txt and verification/cutoff.sha256. Next, control polar tails in the height limit.
2026-12-31. Step 6. Uniform polar tails, null positive levels and the strict polar mass formula. Guarded root and axiom checks passed for 733 modules and 1150 theorems. See verification/polar-tail-axioms.txt and verification/polar-tail.sha256. Next, convergence on moving polar sets.
2026-12-31. Step 6. Moving polar mass and integrated volume converge in normalized coordinates. Guarded root and axiom checks passed for 744 modules and 1163 theorems. See verification/normalized-functional-axioms.txt and verification/normalized-functional.sha256. Next, affine covariance.
2026-12-31. Step 6. Affine covariance and convergence in original coordinates. Guarded root and axiom checks passed for 751 modules and 1170 theorems. See verification/functional-scale-axioms.txt and verification/functional-scale.sha256. Next, two-sided volume comparison.
2026-12-31. Step 6. Explicit two-sided comparison for finite and limiting functionals. Guarded root and axiom checks passed for 755 modules and 1174 theorems. See verification/functional-comparison-axioms.txt and verification/functional-comparison.sha256.
2026-12-31. Step 6. Local absolute continuity from quantitative bounds for both terms. Guarded root and axiom checks passed for 762 modules and 1181 theorems. See verification/functional-ac-axioms.txt and verification/functional-ac.sha256.
2026-12-31. Step 6. Radius measurability, support-radius product inequality, angular integrability, sign and equality case. Guarded root and axiom checks passed for 772 modules and 1193 theorems. See verification/height-loss-axioms.txt and verification/height-loss.sha256. The derivative identity and the height moment inequality remain open.
2026-12-31. Step 6. Right and almost everywhere dissipation identities. Guarded root and axiom checks passed for 785 modules and 1207 theorems. See verification/dissipation-axioms.txt and verification/dissipation.sha256. Next, the height moment inequality.
2026-12-31. Step 6. Conditional monotonicity and projected rigidity reduced to HeightMomentBound. Guarded root and axiom checks passed for 793 modules and 1216 theorems. See verification/rigidity-reduction-axioms.txt and verification/rigidity-reduction.sha256. Next, partition the height interval, control support increments on old sections by the cutoff law and new layers by the mesh size, then bound the radial gradient integral by dilation.
2026-12-31. Step 6. The integrated support gap is at most half the volume primitive. Root and axiom checks passed for 804 modules and 1228 theorems. See verification/support-gap-axioms.txt and verification/support-gap.sha256.
2026-12-31. Step 6. Monotonicity and rigidity for the chosen views proved via radial dilation and the support gap. Guarded root and axiom checks passed for 814 modules and 1238 theorems. See verification/height-limit-axioms.txt and verification/height-limit.sha256. Step 7 begins with constancy along projection fibers.
2026-12-31. Step 7. Fiber constancy, convex descent and projected sublevels by epigraph closure. Guarded root and axiom checks passed for 820 modules and 1244 theorems. See verification/projected-height-axioms.txt and verification/projected-height.sha256. Next prove positivity and finiteness of fiber volumes, then the slicing identity.
2026-12-31. Step 7. Measurable positive finite fiber weights and the section volume formula. Guarded root and axiom checks passed for 828 modules and 1252 theorems. See verification/projected-weight-axioms.txt and verification/projected-weight.sha256. Next, weight concavity via Brunn–Minkowski and growth estimates for the projected gradient measure.
2026-12-31. Step 7. Fiber power concavity relative to Brunn–Minkowski and constancy in full rank. Volume growth at both ends and radius control at large heights. Guarded root and axiom checks passed for 836 modules and 1261 theorems. See verification/weight-shape-axioms.txt and verification/weight-shape.sha256. Next, remove the finite-height cutoff.
2026-12-31. Step 7. Removed the radial cutoff and proved the ambient gradient pushforward. Guarded root and axiom checks passed for 841 modules and 1266 theorems. See verification/ambient-gradient-axioms.txt and verification/ambient-gradient.sha256. Next, identify the projected density as a pushforward and transfer the gradient law.
2026-12-31. Step 7. FiberPush combines the section volume and projected gradient laws for every positive scaling of the self-adjoint limit. The power concavity branch alone uses Brunn–Minkowski. Guarded root and axiom checks passed for 856 modules and 1282 theorems. See verification/fiber-push-axioms.txt and verification/fiber-push.sha256. Next prove the conjugate bounds, restricted slope image formula and the singleton at the origin.
2026-12-31. Step 7. Conjugate finite with minimum zero, both range inclusions, weighted slope mass and characterization of slopes at zero by projected sublevels. Guarded root and axiom checks passed for 867 modules and 1296 theorems. See verification/projected-conjugate-axioms.txt and verification/projected-conjugate.sha256. Next use the slab bound and the small-height volume lower bound to show the common intersection is a singleton.
2026-12-31. Step 7. Projected equation proved for the selected views, with Brunn–Minkowski needed only for power concavity. Root and axiom checks passed for 875 modules and 1306 theorems. See verification/projected-equation-axioms.txt and verification/projected-equation.sha256. Next, diameter normalization and the plateau lemma.
2026-12-31. Step 7. Diameter normalization, locally uniform Hausdorff convergence and homothety under the dyadic hypothesis. Root and axiom checks passed for 886 modules and 1319 theorems. See verification/physical-limit-axioms.txt and verification/physical-limit.sha256. Next identify the gauge on its domain and prove angular rigidity.
2026-12-31. Step 7. Identified the domain and the power of the gauge in the plateau argument. Root and axiom checks passed for 890 modules and 1323 theorems. See verification/dyadic-gauge-axioms.txt and verification/dyadic-gauge.sha256. Next prove angular rigidity.
2026-12-31. Step 7. Pointwise homogeneous transport pair identities. Root and axiom checks passed for 898 modules and 1332 theorems. See verification/homogeneous-pair-axioms.txt and verification/homogeneous-pair.sha256. Next obtain the almost everywhere identities and joint radial law.
2026-12-31. Step 7. Almost everywhere version of the radial formulas in the ball lemma. Root and axiom checks passed for 902 modules and 1337 theorems. See verification/homogeneous-ae-axioms.txt and verification/homogeneous-ae.sha256. Next prove the joint radial law.
2026-12-31. Step 7. Joint law of gauge radius and target direction, almost everywhere positivity and reciprocal support integrability given finite unit mass. Root and axiom checks passed for 912 modules and 1348 theorems. See verification/joint-radial-axioms.txt and verification/joint-radial.sha256. Next tackle the Hessian and variance argument.
2026-12-31. Step 7. Linear algebra of the tangential trace, positive rank-one update and cutoff energy from the stated Hessian identities. Root and axiom checks passed for 919 modules and 1355 theorems. See verification/radial-trace-axioms.txt and verification/radial-trace.sha256. The almost everywhere second-order identities and variance argument remain open.
2026-12-31. Step 7. Uniform slope estimates from quadratic expansion, mutual inverse and positive definite Hessians at almost every transported pair under the classical Alexandrov input. Root and axiom checks passed for 929 modules and 1366 theorems. See verification/inverse-hessians-axioms.txt and verification/inverse-hessians.sha256. Next, support Hessians on the sphere and the explicit angular inverse formula.
2026-12-31. Step 7. Euclidean support Hessian on the sphere, semidefiniteness and radial kernel from the classical Alexandrov input. Root and axiom checks passed for 934 modules and 1371 theorems. See verification/support-hessian-axioms.txt and verification/support-hessian.sha256. Next derive the explicit angular inverse formula.
2026-12-31. Step 7. Explicit angular inverse Hessian proved almost everywhere with the existing Alexandrov input. Root and axiom checks passed for 945 modules and 1382 theorems. See verification/angular-inverse-axioms.txt and verification/angular-inverse.sha256. Next derive the radial projection derivative and change of potential.
2026-12-31. Step 7. Power potential convexity and Hessian transformation, radial derivative, positive definiteness, trace and cutoff identities almost everywhere for each b greater than one. Root and axiom checks passed for 958 modules and 1398 theorems. See verification/angular-trace-axioms.txt and verification/angular-trace.sha256. Next prove the integrated variance and spherical trace estimates.
2026-12-31. Spherical trace bound via finite rotations. 973 modules, 1418 declarations audited. See verification/sphere-trace-axioms.txt and verification/sphere-trace.sha256. The variance lower bound remains open.
2026-12-31. Step 7. Real integral trace estimate and conditional dimension equality and radial contact. 980 modules and 1426 declarations checked. See verification/angular-comparison-axioms.txt and verification/angular-comparison.sha256. The variance lower bound and integrability remain.
2026-12-31. Step 7. Radial contact implies a centered ball, and weighted angular variance is integrable. The homogeneous reduction still requires the angular variance lower bound. 991 modules and 1437 declarations checked. See verification/radial-contacts-axioms.txt and verification/radial-contacts.sha256.
2026-12-31. Step 7. Radial Gamma moments, position variance and trace energy integrals, cancellation and limit at one. Conditional on the weighted position inequality. 1004 modules and 1452 declarations checked. See verification/gauge-moments-axioms.txt and verification/gauge-moments.sha256.
2026-12-31. Step 7. Regularized positions are uniformly bounded and locally Lipschitz. Energy identity, vanishing radial error and Fatou limit verified. Regularized variance estimates and convergence of centers remain. 1019 modules and 1468 declarations checked. See verification/soft-position-axioms.txt and verification/soft-position.sha256.
2026-12-31. Step 7. Clipping, subsequence extraction and angular minimization remove convergence assumptions on regularized centers. Variance estimates remain open. Checked 1024 modules and 1474 declarations. See verification/free-centers-axioms.txt and verification/free-centers.sha256.
2026-12-31. Step 7. Projected ball reduction to the open WeightedVarianceBound proposition. Includes log concavity, finite weighted mass and finite conjugate. 1038 modules, 1487 declarations checked. See verification/weighted-variance-axioms.txt and verification/weighted-variance.sha256. Neither lem:bl nor lem:ball is closed.
2026-12-31. Step 7. Compact exhaustion, moving-center Fatou and convex Lipschitz extension. Checked 1048 modules and 1498 declarations. See verification/variance-exhaustion-axioms.txt and verification/variance-exhaustion.sha256. CompactVarianceBound still required.
2026-12-31. Step 7. Local extension preserves the weighted measures, test derivatives and second expansions on the body. Inverse form order and Fatou remove the quadratic perturbation. Root imports and axiom dependencies verified for 1060 modules and 1511 declarations. See verification/regularized-variance-axioms.txt and verification/regularized-variance.sha256. Smoothing and localization remain open.
2026-12-31. Step 7. At fixed positive perturbation, proved inverse stability, trace domination and variance passage for bounded approximants under convergence and domination hypotheses. 1070 modules and 1524 declarations checked. See verification/approximate-energies-axioms.txt and verification/approximate-energies.sha256. Concrete smoothing and localization still required.
2026-12-31. Step 7. Uniform second-order remainder, signed kernel limit and directional Hessian convergence under moment and representation hypotheses. Checked 1074 modules and 1528 declarations. See verification/kernel-limit-axioms.txt and verification/kernel-limit.sha256. Next verify the kernel identities by integration by parts.
2026-12-31. Step 7. Constructed normalized unit bump, proved kernel moments by integration by parts, differentiated the convolution twice and proved SecondExpansion.mollified_hessian without kernel hypotheses. 1085 modules and 1547 declarations checked. See verification/mollified-hessian-axioms.txt and verification/mollified-hessian.sha256. Variance localization remains open.
2026-12-31. Step 7. Convexity and Lipschitz bounds for mollifications, positive semidefinite Hessian and measurable shifted energy. Checked 1091 modules and 1560 declarations. See verification/mollified-potential-axioms.txt and verification/mollified-potential.sha256. Next transfer the compact variance estimate through smoothing.
2026-12-31. Step 7. Smooth both convex potentials, move the weight into the integrand and pass to the limit. WeightedVarianceBound now follows from SmoothCompactVariance for additive Haar measure. Checked 1096 modules and 1568 declarations. See verification/smooth-compact-axioms.txt and verification/smooth-compact.sha256. The compact estimate and lem:bl remain open.
2026-12-31. Step 7. Localization from whole space via mollified distance, including boundary, Gaussian domination, energy integrability and moving centers. 1106 modules and 1584 declarations checked. See verification/variance-localization-axioms.txt and verification/variance-localization.sha256. SmoothGlobalVariance is still open.
2026-12-31. Step 7. Scalar Brascamp–Lieb input, square integrability, Hessian comparison, coordinate sum and application to the projected ball. 1116 modules, 1599 declarations checked. See verification/scalar-bl-axioms.txt and verification/scalar-bl.sha256. Next identify the probability mean as center.
2026-12-31. Step 7. Probability normalization and variance at the mean for ambient-space tests. Checked 1120 modules and 1605 declarations. See verification/variance-mean-axioms.txt and verification/variance-mean.sha256. Next allow arbitrary finite-dimensional targets.
2026-12-31. Step 7. Lemma bl proved from the scalar literature input with general finite-dimensional targets. Checked 1124 modules and 1610 declarations. See verification/vector-variance-axioms.txt and verification/vector-variance.sha256. Next derive the gauge domain and epigraph identities for lem:ball.
2026-12-31. Step 7. Ball lemma proved for arbitrary positive log-concave weights from Alexandrov and scalar Brascamp–Lieb. Checked 1128 modules and 1619 declarations. See verification/ball-lemma-axioms.txt and verification/ball-lemma.sha256. Next combine dyadic homothety and the projected equation to get full rank and roundness.
2026-12-31. Step 7. Dyadic roundness for diameter-normalized sections under the projected hypotheses. Checked 1131 modules and 1622 declarations. See verification/dyadic-round-axioms.txt and verification/dyadic-round.sha256. Scalar normalization remains open.
2026-12-31. Step 7. Scale convergence from determinant and higher-rank limits, then scalar normalization locally uniformly in positive height. Checked 1136 modules and 1627 declarations. See verification/plateau-scale-axioms.txt and verification/plateau-scale.sha256. The positive radius coefficient, potential and functional limits remain to be identified.
2026-12-31. Step 7. Radius formula for scalar round limits under convergence of scalar sections and measures. Verified 1141 modules and 1632 declarations. See verification/plateau-radius-axioms.txt and verification/plateau-radius.sha256. Potential and functional convergence and assembly remain open.
2026-12-31. Step 7. Scalar coordinates preserve the measure bounds and functional. From round section convergence obtain the radius and functional limit in integral form. Verified 1146 modules and 1639 declarations. See verification/scalar-section-limits-axioms.txt and verification/scalar-section-limits.sha256.
2026-12-31. Step 7. Quantitative comparison on compact height intervals and locally uniform potential convergence for round limiting sections. Verified 1151 modules and 1645 declarations. See verification/round-potential-axioms.txt and verification/round-potential.sha256.
2026-12-31. Step 7. Explicit radial model, section identity and potential and functional limits given scalar convergence to a round family. Verified 1158 modules and 1653 declarations. See verification/scalar-plateau-axioms.txt and verification/scalar-plateau.sha256. Next assemble the affine subsequences.
2026-12-31. Step 7. Extracted round scalar limits from the dyadic hypothesis and the original measure bounds. Verified 1164 modules and 1661 declarations. See verification/dyadic-subsequence-axioms.txt and verification/dyadic-subsequence.sha256.
2026-12-31. Step 7. Plateau lemma proved for the original sequence with only dyadic tests. Checked 1167 modules and 1665 declarations. See verification/plateau-axioms.txt and verification/plateau.sha256. Next prove propagation in height.
2026-12-31. Canonical sections and dyadic functional convergence verified. Root import passed for 1169 modules, 1668 declarations audited. See verification/polar-functional-axioms.txt and verification/polar-functional.sha256.
2026-12-31. Uniform doubling and finite plateau criterion verified. Root import passed for 1175 modules, 1675 declarations audited. See verification/finite-plateau-axioms.txt and verification/finite-plateau.sha256. Both propagation implications remain open.
2026-12-31. Step 7. Proved propagation in height in both directions for the entire normalized problem. All five numbered statements of step 7 now have phase-one proofs. 23 of 39 overall. Root import passed for 1181 modules, 1684 declarations audited. See verification/propagation-axioms.txt and verification/propagation.sha256. Next derive growth loss and qualitative stability.
2026-12-31. Derived the uniform upper bound, iteration and qualitative stability on the positive lower bound branch of gap.tex. Root import passed for 1188 modules, 1693 declarations audited. See verification/qualitative-stability-axioms.txt and verification/qualitative-stability.sha256. The qualitative estimate is unnumbered in the claim register. Next derive polynomial volume loss.
2026-12-31. Growth gap in gap.tex. Verified the power loss, sphere lower bound, qualitative alternative and exact radial alternative at D=1. Root import passed for 1199 modules, 1706 declarations audited. See verification/growth-gap-axioms.txt and verification/growth-gap.sha256. 23/39 numbered claims. Next work on linear stability.
2026-12-31. Step 8. Proved lem:modes for classical polar solutions with spherical harmonic separation as an explicit literature input. Root import passed for 1209 modules, 1717 declarations audited. See verification/modes-axioms.txt and verification/modes.sha256. 24/39 numbered claims. Next derive the local replacement estimates.
2026-12-31. Step 8. Local replacement with exact Alexandrov measure and value estimates under two quadratic bounds. Root import passed for 1220 modules, 1732 declarations audited. See verification/replacement-value-axioms.txt and verification/replacement-value.sha256. The full replacement lemma remains open.
2026-12-31. Step 8. Derived the uniform radial quadratic bounds on the closed annulus and applied the local replacement theorem. Root import passed for 1225 modules, 1740 declarations audited. See verification/annular-replacement-axioms.txt and verification/annular-replacement.sha256. Next normalize the sections for interior regularity.
2026-12-31. Step 8. Normalized the tilted section of the annular replacement between balls of radii one and three halves with uniform bounds for the linear map. Verified 1236 modules and 1752 declarations. See verification/normalized-section-axioms.txt and verification/normalized-section.sha256.
2026-12-31. Step 8. Proved the model measure off the origin and uniform bounds for its density composed with inverse section maps. Root import passed for 1245 modules and 1761 declarations audited. See verification/model-density-axioms.txt and verification/model-density.sha256.
2026-12-31. Step 8. Proved the affine transformation law and normalized replacement equation, including uniform density bounds. Root import passed for 1250 modules and 1766 declarations audited. See verification/normalized-equation-axioms.txt and verification/normalized-equation.sha256.
2026-12-31. Step 8. Established uniform normalized Hessian and half-Hölder bounds relative to De Philippis–Figalli Theorem 2.19 and proved the C2 pullback. Root import passed for 1257 modules, 1772 declarations audited. See verification/interior-half-axioms.txt and verification/interior-half.sha256.
2026-12-31. Step 8. Pulled back the normalized Hessian bounds to the physical ball, including the scaled half-Hölder estimate and exact Alexandrov measure. Root import passed for 1266 modules, 1781 declarations audited. See verification/physical-hessian-axioms.txt and verification/physical-hessian.sha256.
2026-12-31. Step 8. Derived the pointwise determinant identity and uniform ellipticity from the measure identity, convexity and C2 bounds. Root import passed for 1277 modules, 1794 declarations audited. See verification/elliptic-replacement-axioms.txt and verification/elliptic-replacement.sha256. Next linearize the determinant for Schauder estimates.
2026-12-31. Step 8. Proved determinant linearization with bounded, elliptic and scaled Hölder coefficients. Root import passed for 1289 modules and 1807 declarations audited. See verification/linearization-axioms.txt and verification/linearization.sha256. Next apply this to the radial model and replacement.
2026-12-31. Step 8. Proved lem:replacement including the scaled sum of sup norms and the unit-ball Hessian bounds, with the homogeneous linear Schauder estimate as an explicit literature input. Root import passed for 1300 modules and 1818 declarations audited. See verification/replacement-axioms.txt and verification/replacement.sha256. Phase 1 now covers 25 of 39 numbered statements. Next tackle cor:preliminary.
2026-12-31. Step 8. Proved the implication from the global value estimate to all supporting slopes in cor:preliminary. Root import passed for 1313 modules and 1835 declarations audited. See verification/linear-slopes-axioms.txt and verification/linear-slopes.sha256. Next prove the value estimate by contradiction.
2026-12-31. Step 8. Normalized the failure sequence and excluded radial linear limits. Root import passed for 1317 modules and 1839 declarations audited. See verification/value-failure-axioms.txt and verification/value-failure.sha256. Next establish compactness and identify the limiting PDE.
2026-12-31. Step 8. Extracted a locally uniform limit from the normalized failure sequence using the supporting slope bound. Root import passed for 1323 modules and 1845 declarations audited. See verification/error-compactness-axioms.txt and verification/error-compactness.sha256. Next identify the limiting PDE.
2026-12-31. Step 8. Passed equal Hessian determinants to the linearized equation at points of second derivative convergence. Root import passed for 1326 modules and 1848 declarations audited. See verification/det-limit-axioms.txt and verification/det-limit.sha256. Still need local second derivative compactness for replacements and the radial form of the equation.
2026-12-31. Step 8. Computed the Cartesian trace and radial coefficient of the linearized operator at W. Root import passed for 1330 modules and 1853 declarations audited. See verification/model-trace-axioms.txt and verification/model-trace.sha256. Next compute the angular Laplacian and prove local second derivative compactness.
2026-12-31. Step 8. Derived the angular Laplacian and RadialLinearSolution from local Hessian limits of replacements. Root import passed for 1339 modules and 1865 declarations audited. See verification/polar-equation-axioms.txt and verification/polar-equation.sha256. Next prove local second derivative compactness and apply it at all radii.
2026-12-31. Step 8. Proved high_branch_linear at unit density, including the local Hessian compactness argument with the Hölder seminorm portion of the classical linear interior estimate as an explicit input. Root import passed for 1349 modules and 1876 declarations audited. See verification/high-branch-axioms.txt and verification/high-branch.sha256. Next combine the alternatives and restore D.
2026-12-31. Step 8. Proved cor:preliminary including exact rigidity at critical growth for all D > 0. Root import passed for 1354 modules and 1887 declarations audited. See verification/preliminary-axioms.txt and verification/preliminary.sha256. Phase 1 now covers 26 of 39 numbered statements. Next prove lem:reflection.
2026-12-31. Reflection direction and reduction to weighted localization. Root import passed for 1360 modules and 1900 declarations audited. See verification/reflection-direction-axioms.txt and verification/reflection-direction.sha256. The localization premise remains open, so the count stays at 26 of 39.
2026-12-31. Step 8. Weighted localization and strict directional positivity proved. Root import passed for 1367 modules and 1908 declarations audited. See verification/weighted-localization-axioms.txt and verification/weighted-localization.sha256. Next compare reflected values on the hemisphere and half-ball.
2026-12-31. Step 8. Proved the upper annulus slope gap and hemisphere comparison. Root import passed for 1369 modules and 1910 declarations audited. See verification/hemisphere-axioms.txt and verification/hemisphere.sha256. Next extend the comparison into the half-ball.
2026-12-31. Step 8. Proved lem:reflection from the projected equation by weighted localization and half-ball comparison. Root import passed for 1378 modules and 1921 declarations audited. See verification/cone-reflection-axioms.txt and verification/cone-reflection.sha256. Phase 1 covers 27 of 39 statements. Next prove lem:least.
2026-12-31. Step 8. Proved unboundedness from projected mass and the minimal-domain argument for compact families of fixed long dimension closed under rebasing. Root import passed for 1388 modules and 1933 declarations audited. See verification/minimal-domain-axioms.txt and verification/minimal-domain.sha256. Next construct the family for lem:least. Count remains 27 of 39.
2027-01-01. Step 8. Constructed the late section family, proved its sequential description, compactness, normalization and rebasing, and applied minimality with variable long dimension. Root import passed for 1397 modules and 1948 declarations audited. See verification/late-family-axioms.txt and verification/late-family.sha256. Next verify nonemptiness and select the minimum dimension.
2027-01-01. Step 8. Proved nonemptiness for pinched potentials, existence of a positive minimum dimension and the conditional fullness result for any minimizer. Root import passed for 1400 modules and 1953 declarations audited. See verification/least-dimension-axioms.txt and verification/least-dimension.sha256. Next extract projected data and bound the rank of each late limit. The count stays at 27 of 39.
2027-01-01. Step 8. Proved strict dimension drop for the rotated family under power loss and identified physical chart limits in affine coordinates. Root import passed for 1410 modules and 1964 declarations audited. See verification/rank-drop-axioms.txt and verification/rank-drop.sha256. Next obtain the projected equation for every member. Count remains 27 of 39.
2027-01-01. Step 8. Extracted projected data for every late limit and proved the full-space constant-weight equation for every minimizer. Root import passed for 1416 modules and 1970 declarations audited. See verification/least-equation-axioms.txt and verification/least-equation.sha256. Next prove growth and radial classification. Count remains 27 of 39.
2027-01-01. Step 8. Proved both least-dimension power laws for k ≥ 2 by descent. Root import passed for 1426 modules and 1980 declarations audited. See verification/least-higher-axioms.txt and verification/least-higher.sha256. Rank one remains open. Count stays at 27 of 39.
2027-01-01. Step 8. Closed lem:least for all minimum dimensions including rank one. Root import passed for 1431 modules and 1986 declarations audited. See verification/least-axioms.txt and verification/least.sha256. Phase 1 now covers 28 of 39 numbered statements. Next prove propagation of the axis ratio for pr:split.
2027-01-01. Step 8. Proved comparison of nested axes in arbitrary frames and conditional power decay of the next relative axis at every later height. Root import passed for 1440 modules and 1995 declarations audited. See verification/axis-decay-axioms.txt and verification/axis-decay.sha256. The geometric hypotheses and convergence of planes in pr:split remain open. Count remains 28 of 39.
2027-01-01. Step 8. Derived operator-norm rotation bounds and convergence to a k-plane under the propagation hypotheses. Root import passed for 1449 modules and 2005 declarations audited. See verification/plane-limit-axioms.txt and verification/plane-limit.sha256. The hypotheses and centered projection bound remain open in pr:split. Count stays at 28 of 39.
2027-01-01. Step 8. Derived uniform centered projection and long-axis lower bounds from the least-dimension lemma for late sections with small next-axis ratio. Root import passed for 1465 modules and 2022 declarations audited. See verification/centered-projection-axioms.txt and verification/centered-projection.sha256. Initial entry and the growth and determinant estimates remain open in pr:split. Count stays at 28 of 39.
2027-01-01. Step 8. Proved initial small axis ratio via Hausdorff distance to a minimum-dimensional limit. Root import passed for 1470 modules and 2027 declarations audited. See verification/axis-entry-axioms.txt and verification/axis-entry.sha256. Growth, determinant estimates and propagation in pr:split remain open. Count stays at 28 of 39.
2027-01-01. Step 8. Derived uniform one-step diameter and long-axis growth and the upper-height projection estimate from the least-dimensional profile. Root import passed for 1475 modules and 2032 declarations audited. See verification/long-growth-axioms.txt and verification/long-growth.sha256. Determinant control and iteration remain open in pr:split. Count stays at 28 of 39.
2027-01-01. Step 8. Derived uniform volume and determinant growth using affine subsequences and cancellation of the common Jacobian. Root import passed for 1482 modules and 2040 declarations audited. See verification/determinant-growth-axioms.txt and verification/determinant-growth.sha256. Combining the bounds and iterating in pr:split remain open. Count stays at 28 of 39.
2027-01-01. Step 8 complete in phase 1. Proved pr:split in AxisSplitting.lean for normalized potentials with fixed positive loss exponent, including frame existence, power decay at all late heights and convergence of the long plane. Root import passed for 1490 modules and 2048 declarations audited. See verification/axis-splitting-axioms.txt and verification/axis-splitting.sha256. Count 29 of 39. Next step 9 begins with lem:short-plane.
2027-01-01. Step 9. Proved the two-sided estimate for fixed short slices via parallel fibers and Fubini under the projection conclusions of splitting. Root import passed for 1497 modules and 2058 declarations audited. See verification/short-slice-axioms.txt and verification/short-slice.sha256. Doubling and bounded projections remain open in lem:short-plane. Count stays at 29 of 39.
