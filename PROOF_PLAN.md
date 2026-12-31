# Proof plan for the full manuscript

[Paper](https://arxiv.org/abs/2612.45031) · [Theorem guide](README.md) · [Statement inventory and assumptions](Claims.md)

Phase 1 covers the paper's new proofs. Theorems from earlier literature may appear as explicit hypotheses with the precise source and the place where they are used. Each numbered statement belongs to one step below. The final review also covers arguments outside numbered statements. Steps are mathematical milestones, not equal units of effort.

| Step | Mathematical objective and completion criterion | Paper labels | State |
|---|---|---|---|
| 1 | Normalize sections, control mass and compression, count long axes and prove the sharp local estimates. | lem:exposed lem:normal-mass lem:compression lem:long th:local | Proved |
| 2 | Bound the contact dimension and identify restricted dual contact sets. | th:dimension lem:contact | Proved in phase 1 |
| 3 | Identify quantile regions, prove median uniqueness and characterize the range. Include all admissible normal dimensions and cone shapes. | lem:regions th:unique th:range th:cone-shape | Proved in phase 1 |
| 4 | Control the inverse scale and construct a single homeomorphism for all contours. | cor:inverse cor:contours | Proved in phase 1 |
| 5 | [Ray example checked](RAY.md). Prove the tube mass bounds, optimize the flatness exponent, prove sharpness and the quadratic separation criterion. | pr:ray pr:flat | Proved in phase 1 |
| 6 | Compare the two descriptions of dual sections. Prove the cutoff estimate and pass to the height limit. | lem:views lem:cutoff pr:height-limit | Proved for the selected views. See [monotonicity and rigidity](P21481/HeightLimit.lean) |
| 7 | Derive the projected law, identify plateaus, establish the variance and ball estimates and propagate the gap. | pr:project lem:plateau lem:bl lem:ball lem:propagation | [Projected equation](P21481/ProjectedEquation.lean) proved in phase 1. The [plateau argument](P21481/PlateauHomothety.lean) reaches homothety. The [gauge formula](P21481/DyadicGauge.lean) holds on the open domain. The [joint radial law](P21481/JointRadialLaw.lean) is proved. The [inverse identity](P21481/InverseHessiansAE.lean) follows from Alexandrov’s theorem. The [angular inverse formula](P21481/AngularInverseAE.lean) is proved. The [trace and cutoff formulas](P21481/AngularTraceAE.lean) hold almost everywhere. The [spherical trace bound](P21481/SupportSphericalTrace.lean) gives the upper bound in (angular). The [weighted variance is integrable](P21481/AngularVarianceIntegrable.lean). The [position test reduction](P21481/HomogeneousBallOfPosition.lean) includes the radial integration and the limit as the exponent decreases to one. The [regularized position tests](P21481/SoftPositionTest.lean) are admissible. The [compactness and minimization argument](P21481/HomogeneousBallOfFreeCenters.lean) removes the common center hypothesis. The [projected ball reduction](P21481/ProjectedBallOfWeightedVariance.lean) derives the estimates from [WeightedVarianceBound](P21481/WeightedVarianceBound.lean). The [regularization argument](P21481/WeightedVarianceOfRegularized.lean) reduces this to [a compact estimate](P21481/RegularizedVarianceBound.lean). [Mollifying the potentials](P21481/WeightedVarianceOfSmoothCompact.lean) leaves [the smooth compact estimate](P21481/SmoothCompactVariance.lean) open. |
| 8 | Prove replacement and mode estimates, preliminary stability, cone reflection, the spectral bound and splitting. | lem:replacement lem:modes cor:preliminary lem:reflection lem:least pr:split | Open |
| 9 | Control short planes and cylindrical profiles. Include fast growth, uniqueness of the limiting subspace, radial rigidity and realization of every exponent. | lem:short-plane cor:cylinder pr:fast th:liouville | Open |
| 10 | Prove the planar Green estimate and logarithmic balance, then deduce the transverse and full planar asymptotics. | lem:plane-green cor:planar-transverse th:planar | Open |
| 11 | Prove the tangent and contrast statements and deduce oscillation with the original quantifiers. | th:tangent th:contrast cor:oscillation | Open |
| 12 | Compare Lean types against the manuscript, including unnumbered deductions, constants, examples and endpoint cases. Verify literature inputs, rebuild from pinned sources, inspect dependencies and publish the final report. | All statements | Pending |

## Order of work

Steps 1–4 supply the local geometry and transport results for step 5. Steps 6–9 form the main classification argument. The planar and tangent results are separate checks after the relevant classification estimates are available. For each step, verify intermediate lemmas independently where possible, then compile the combined theorem and inspect its hypotheses before changing the inventory.

A step closes only when the stated conclusion follows under the paper's hypotheses and documented prior results. The last step must flag any assumption that reproduces an original assertion of this paper. Further formalization of the cited literature is tracked separately from phase 1.
