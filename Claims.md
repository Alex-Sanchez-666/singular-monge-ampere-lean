# Zenodo v4 proof obligations

Each row tracks a complete statement. Partial results in README.md do not close a row. Unnumbered arguments and external inputs also require review.

| Source | Kind | Label | Statement SHA-256 prefix | Status |
|---|---|---|---|---|
| introduction.tex 70 | theorem | th:local | 10b5f6546e9b9652 | proved by local_regularity in LongAxes.lean, including both pointwise rates and closed-ball diameter bounds |
| introduction.tex 159 | theorem | th:liouville | b8c43880d81e882d | open |
| introduction.tex 364 | theorem | th:unique | e2092f1ea79e7462 | phase 1 proved in MedianRates and FullSupport, given the McCann transport and using Figalli off zero only for full support |
| introduction.tex 405 | theorem | th:range | af61360fcd38406f | all continuity, fiber, homeomorphism and image clauses proved in RangeTopology with ContactSum, dimension bound and low-dimensional full range proved in RangeDimension, j=0 realized in BallRealization, j=1 realized in RayRealization, higher-dimensional realizations open |
| uniqueness.tex 13 | lemma | lem:regions | d5ce8eab6136ab24 | proved for the given transport potential via ConvexRegions, GradientRegions and MedianRates |
| scale.tex 50 | lemma | lem:exposed | 90327c2af479e959 | proved in OneSided.lean with effective domain and open test sets |
| scale.tex 172 | lemma | lem:normal-mass | f0e630c74410d686 | proved in JohnMass.lean in adjoint coordinates with fixed ball volumes retained |
| compression.tex 3 | lemma | lem:compression | 06a0339f2565dcf0 | proved in Compression.lean for the common SectionBlowup sequence |
| long-axes.tex 3 | lemma | lem:long | 49239a9def5d07cd | proved by long_axis_count in LongAxes.lean on the common SectionBlowup sequence |
| contact.tex 15 | theorem | th:dimension | 6c6d7a2f4fe72b17 | proved by contact_dimension in ContactDimension, including the tangent mass limit |
| monotonicity.tex 59 | lemma | lem:views | ef4b855a6a582022 | open |
| monotonicity.tex 109 | proposition | pr:height-limit | 341b31f01af245ea | open |
| height-limit.tex 34 | lemma | lem:cutoff | 4f309623a1a269e8 | open |
| projected-law.tex 17 | proposition | pr:project | 04e5a72ddfe05724 | open |
| projection.tex 18 | lemma | lem:plateau | cbcc1f106ab98866 | open |
| variance.tex 13 | lemma | lem:bl | d1e452fe3d3589e9 | open |
| variance.tex 53 | lemma | lem:ball | ef9a6dae3611b329 | open |
| gap.tex 18 | lemma | lem:propagation | 91f5c7a65d2b5cd6 | open |
| linear-stability.tex 8 | lemma | lem:replacement | fa813feb2cdfc747 | open |
| linear-stability.tex 63 | lemma | lem:modes | cba5737b869dde9d | open |
| linear-stability.tex 130 | corollary | cor:preliminary | 94b4b15a6b0d8343 | open |
| cone-reflection.tex 24 | lemma | lem:reflection | ba3e3df0f71cf215 | open |
| spectrum.tex 43 | lemma | lem:least | 047954623f8c54ed | open |
| spectrum.tex 117 | proposition | pr:split | 0704256bd76f3eb3 | open |
| short-plane.tex 10 | lemma | lem:short-plane | 08fe923edc8fb5ed | open |
| profiles.tex 28 | corollary | cor:cylinder | 38a9bb68c04d9bb3 | open |
| fast.tex 10 | proposition | pr:fast | a0dcbed97dac605b | open |
| ray.tex 16 | proposition | pr:ray | 06a8446e2764ac7d | exact derivative, determinant, smooth density and two-sided bounds proved on the half-space in RayJacobian through RayDensitySmooth. Strict convexity of the closure, boundedness, openness and gradient injectivity proved in RayShape, RayClosure and RaySupporting. Exact image, probability, median and normal cone proved in RayRealization, boundary membership in RayFrontier |
| range.tex 94 | lemma | lem:contact | 22609ab1296693e3 | phase 1 proved by contact_rigidity in ContactRigidity with ContactSum |
| contours.tex 7 | corollary | cor:contours | d8a2cf74a579596c | open |
| inverse-scale.tex 11 | corollary | cor:inverse | 09b043600f6163c3 | phase 1 proved by inverse_slope_scale and inverse_rank_scale, with ContactSum only for the distribution function |
| inverse-scale.tex 36 | proposition | pr:flat | 7842970d5f33b811 | open |
| tangent.tex 13 | theorem | th:tangent | c1c11c892af8921e | open |
| tangent.tex 41 | theorem | th:contrast | 8486fbc7aed5270a | open |
| tangent.tex 119 | corollary | cor:oscillation | e21512f9ddf764c1 | open |
| cones.tex 7 | theorem | th:cone-shape | a62a7179d3959d91 | SectionNormals proves the polar formula and dimension for homogeneous sublevels. SectionTransport proves image and transport under explicit analytic hypotheses. ConeCalculus proves the integral potential gradient and norm identities, homogeneity, boundedness and closure control for admissible kernels. ConeRealization proves strict convexity, smooth density and all transport conclusions conditional on kernel properties, two inverse-power concavity inequalities and uniform density bounds. AngularExtension constructs the smooth scaled gradient extension with boundary value Dq/2. KernelPowers proves both inverse-power concavity inequalities for all sufficiently small positive τ from gauge and kernel data. ConeKernelData constructs the smooth kernel, proves its coercivity, edge formula and closed finite sublevels, and supplies the concavity conditions. ConeDensityReduction combines this with realization. GaugeBounds proves uniform Hessian bounds for the squared Minkowski functional via the implicit function theorem and boundary curvature. CurvedRealization handles both intervals and positive-curvature sections conditional on the inverse density estimate. AngularHessianBounds and AngularGradientValue prove both inequalities in eq:angular-bounds and uniform boundedness of V. AngularSizeBounds proves the two-sided growth of G for each fixed positive τ from the kernel collar formula and gauge hypotheses. ConeRankBounds controls the full gradient by S = L δ^(-β). ConeDetAlgebra proves exact cancellation of the model determinant powers. AngularModelBounds computes the rank-one angular model determinant and bounds the angular Hessian by its quadratic form. DetCompareForms proves determinant comparison by spectral decomposition and positive rank-one increments. AngularHessianDet bounds the determinant of the actual angular Hessian. ConeHessianEnergy proves the full Hessian comparison including radial and mixed terms for sufficiently small positive τ. ConeModelDet computes the full comparison determinant after a unit shear and orthogonal splitting. BlockEnergy controls the projected components. ConeDetReduction derives the density bounds and realization conditional on the remaining Jacobian determinant comparison with S^(d-1) |
| planar.tex 10 | theorem | th:planar | ad511d1aae5da392 | open |
| planar.tex 128 | lemma | lem:plane-green | 12943408078f536d | open |
| log-balance.tex 133 | corollary | cor:planar-transverse | 5a4f8c63493868a1 | open |

## Phase 1

Prove the new arguments of v4 relative to prior literature. Record external
results as explicit hypotheses, with their source and use. In particular,
the transport results start from the convex potential and gradient law
supplied by McCann as cited in introduction.tex. Existence of that transport
is outside phase 1. An assumption on a new assertion of v4 does not close it.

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
