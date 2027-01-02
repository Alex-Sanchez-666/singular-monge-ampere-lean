# From the paper to Lean

[arXiv:2612.45031](https://arxiv.org/abs/2612.45031) · [Overview](README.md) · [Assumptions](GUIDE.md#what-is-assumed) · [Detailed notes](Claims.md)

[Main theorems](#main-theorems) · [Local geometry](#local-geometry) · [Limits and projection](#limits-and-projection) · [Rigidity and growth](#rigidity-and-growth) · [Transport and the median](#transport-and-the-median) · [Cones and the plane](#cones-and-the-plane)

Numbers follow the shared theorem counter in the arXiv source. **From the law** constructs the transport from the probability measure. **Stronger proof** links to a [phase 2 reduction](PHASE2.md). Follow **proof** to the declaration or **type** to its full Lean signature. Multiple entries in a row cover different parts of one result.

[Continuation remark and thin cylinders](#beyond-the-39-results) · [How to verify this index](#reproducing-the-index)

## Main theorems

| Result | Source | Lean |
|---|---|---|
| **Theorem 1.1 · Local regularity**<br>`th:local` | introduction.tex 70 | `local_regularity` · [proof](P21481/LongAxes.lean#L71) · [type](verification/phase1-types.txt#L1) |
| **Theorem 1.2 · Growth and rigidity**<br>`th:liouville` | introduction.tex 159 | `liouville` · **[stronger proof](P21481/GrowthLinearEstimates.lean#L16)** · [type](verification/phase2-types.txt#L8320) · original [proof](P21481/Liouville.lean#L17) · [type](verification/phase1-types.txt#L4)<br>`realize_radial` · [proof](P21481/ExactDensity.lean#L27) · [type](verification/phase1-types.txt#L42)<br>`realize_fast_density` · **[stronger proof](P21481/FastDirichlet.lean#L38)** · [type](verification/phase2-types.txt#L6577) · original [proof](P21481/RealizeFastDensity.lean#L14) · [type](verification/phase1-types.txt#L50)<br>`growth_in_dimension_three` · **[stronger proof](P21481/GrowthLinearEstimates.lean#L38)** · [type](verification/phase2-types.txt#L8343) · original [proof](P21481/GrowthThree.lean#L14) · [type](verification/phase1-types.txt#L73) |
| **Theorem 1.3 · The median and its scale**<br>`th:unique` | introduction.tex 364 | `median_scale_local_density` · **[from the law](P21481/MedianFromLaw.lean#L11)** · [type](verification/phase2-types.txt#L4745) · original [proof](P21481/MedianRates.lean#L12) · [type](verification/phase1-types.txt#L115)<br>`median_scale_convex_support` · **[from the law](P21481/MedianFromLaw.lean#L21)** · [type](verification/phase2-types.txt#L4761) · original [proof](P21481/MedianRates.lean#L26) · [type](verification/phase1-types.txt#L130)<br>`full_support_homeomorphism` · **[stronger proof](P21481/FullSupportClosed.lean#L10)** · [type](verification/phase2-types.txt#L1667) · **[from the law](P21481/FullSupportFromLaw.lean#L11)** · [type](verification/phase2-types.txt#L4781) · original [proof](P21481/FullSupport.lean#L31) · [type](verification/phase1-types.txt#L146) |
| **Theorem 1.4 · Range of the distribution function**<br>`th:range` | introduction.tex 405 | `distribution_range` · **[stronger proof](P21481/RangeClosed.lean#L22)** · [type](verification/phase2-types.txt#L1696) · **[from the law](P21481/RangeFromLaw.lean#L13)** · [type](verification/phase2-types.txt#L4793) · original [proof](P21481/DistributionRange.lean#L15) · [type](verification/phase1-types.txt#L159)<br>`low_dimension_full_range` · **[stronger proof](P21481/RangeClosed.lean#L39)** · [type](verification/phase2-types.txt#L1727) · **[from the law](P21481/RangeFromLaw.lean#L31)** · [type](verification/phase2-types.txt#L4827) · original [proof](P21481/RangeDimension.lean#L35) · [type](verification/phase1-types.txt#L191)<br>`realize_normal_dimension` · [proof](P21481/RealizeNormalDimension.lean#L15) · [type](verification/phase1-types.txt#L207) |

## Local geometry

| Result | Source | Lean |
|---|---|---|
| **Lemma 2.1 · Central regions and their laws**<br>`lem:regions` | uniqueness.tex 13 | `unitBall_regions` · [proof](P21481/ConvexRegions.lean#L95) · [type](verification/phase1-types.txt#L224)<br>`unitBall_regions_inter` · [proof](P21481/ConvexRegions.lean#L113) · [type](verification/phase1-types.txt#L236)<br>`gradient_region_inverse` · **[from the law](P21481/RankPotentialLaw.lean#L32)** · [type](verification/phase2-types.txt#L4717) · original [proof](P21481/GradientRegions.lean#L9) · [type](verification/phase1-types.txt#L240)<br>`gradient_region_law` · **[from the law](P21481/RankPotentialLaw.lean#L37)** · [type](verification/phase2-types.txt#L4726) · original [proof](P21481/GradientRegions.lean#L17) · [type](verification/phase1-types.txt#L249)<br>`median_null` · **[from the law](P21481/RankPotentialLaw.lean#L46)** · [type](verification/phase2-types.txt#L4740) · original [proof](P21481/GradientRegions.lean#L33) · [type](verification/phase1-types.txt#L264) |
| **Lemma 3.1 · Localization from one side**<br>`lem:exposed` | scale.tex 50 | `one_sided_localization` · [proof](P21481/OneSided.lean#L14) · [type](verification/phase1-types.txt#L271) |
| **Lemma 3.2 · Mass and width in John coordinates**<br>`lem:normal-mass` | scale.tex 172 | `john_mass_and_width` · [proof](P21481/JohnMass.lean#L15) · [type](verification/phase1-types.txt#L294) |
| **Lemma 3.3 · Blow-up and compression of sections**<br>`lem:compression` | compression.tex 3 | `section_blowup` · [proof](P21481/SectionBlowup.lean#L13) · [type](verification/phase1-types.txt#L331)<br>`compression` · [proof](P21481/Compression.lean#L104) · [type](verification/phase1-types.txt#L343) |
| **Lemma 3.4 · Counting long axes**<br>`lem:long` | long-axes.tex 3 | `long_axis_count` · [proof](P21481/LongAxes.lean#L63) · [type](verification/phase1-types.txt#L353) |
| **Theorem 3.5 · Dimension of the contact set**<br>`th:dimension` | contact.tex 15 | `contact_dimension` · [proof](P21481/ContactDimension.lean#L17) · [type](verification/phase1-types.txt#L360) |

## Limits and projection

| Result | Source | Lean |
|---|---|---|
| **Lemma 4.1 · Affine views of a solution**<br>`lem:views` | monotonicity.tex 59 | `affine_views` · [proof](P21481/Views.lean#L16) · [type](verification/phase1-types.txt#L371)<br>`ProjectedViewLaw.principal` · [proof](P21481/PrincipalViewLaw.lean#L11) · [type](verification/phase1-types.txt#L420) |
| **Proposition 4.2 · Monotonicity in the limit**<br>`pr:height-limit` | monotonicity.tex 109 | `original_functional_limit` · [proof](P21481/OriginalFunctionalLimit.lean#L11) · [type](verification/phase1-types.txt#L431)<br>`limit_functional_bounds` · [proof](P21481/LimitFunctionalBounds.lean#L10) · [type](verification/phase1-types.txt#L462)<br>`limit_functional_ac` · [proof](P21481/LimitFunctionalAC.lean#L16) · [type](verification/phase1-types.txt#L485)<br>`height_dissipation_ae` · [proof](P21481/HeightDissipationAE.lean#L14) · [type](verification/phase1-types.txt#L502)<br>`height_limit` · [proof](P21481/HeightLimit.lean#L13) · [type](verification/phase1-types.txt#L528) |
| **Lemma 4.3 · Cutoff estimates**<br>`lem:cutoff` | height-limit.tex 34 | `cutoff_lemma` · [proof](P21481/CutoffLemma.lean#L15) · [type](verification/phase1-types.txt#L559) |
| **Proposition 4.4 · The projected equation**<br>`pr:project` | projected-law.tex 17 | `physical_limit` · [proof](P21481/PhysicalLimit.lean#L12) · [type](verification/phase1-types.txt#L586)<br>`projected_equation` · [proof](P21481/ProjectedEquation.lean#L18) · [type](verification/phase1-types.txt#L609) |
| **Lemma 5.1 · Plateaus of the height functional**<br>`lem:plateau` | projection.tex 18 | `plateau_lemma` · **[stronger proof](P21481/ProjectionBL.lean#L16)** · [type](verification/phase2-types.txt#L5556) · original [proof](P21481/PlateauLemma.lean#L20) · [type](verification/phase1-types.txt#L647) |
| **Lemma 5.2 · Vector variance**<br>`lem:bl` | variance.tex 13 | `vector_variance_lemma` · **[stronger proof](P21481/VectorBL.lean#L17)** · [type](verification/phase2-types.txt#L5454) · original [proof](P21481/VectorVarianceLemma.lean#L15) · [type](verification/phase1-types.txt#L692)<br>[Scalar inequality](P21481/ScalarBLProof.lean#L18) · [type](verification/phase2-types.txt#L5433) · [proof outline](PHASE2.md#scalar-variance) |
| **Lemma 5.3 · The ball estimate**<br>`lem:ball` | variance.tex 53 | `ball_lemma` · **[stronger proof](P21481/BallBL.lean#L16)** · [type](verification/phase2-types.txt#L5436) · original [proof](P21481/BallLemma.lean#L16) · [type](verification/phase1-types.txt#L719) |
| **Lemma 5.4 · Propagation in height**<br>`lem:propagation` | gap.tex 18 | `propagation_in_height` · **[stronger proof](P21481/ProjectionBL.lean#L54)** · [type](verification/phase2-types.txt#L5595) · original [proof](P21481/PropagationInHeight.lean#L12) · [type](verification/phase1-types.txt#L740) |

## Rigidity and growth

| Result | Source | Lean |
|---|---|---|
| **Lemma 5.5 · Replacement by a supremum**<br>`lem:replacement` | linear-stability.tex 8 | `replacement_supremum` · **[stronger proof](P21481/ReplacementLinearEstimates.lean#L10)** · [type](verification/phase2-types.txt#L8781) · original [proof](P21481/ReplacementSupremum.lean#L11) · [type](verification/phase1-types.txt#L759)<br>[Both Schauder estimates](P21481/SchauderProof.lean#L50) · [type](verification/phase2-types.txt#L8318) · [proof outline](PHASE2.md#schauder-estimates) |
| **Lemma 5.6 · Spherical modes**<br>`lem:modes` | linear-stability.tex 63 | `modes_global` · **[stronger proof](P21481/ModesSpherical.lean#L8)** · [type](verification/phase2-types.txt#L4068) · original [proof](P21481/ModesGlobal.lean#L8) · [type](verification/phase1-types.txt#L800)<br>`modes_lemma` · **[stronger proof](P21481/ModesSpherical.lean#L15)** · [type](verification/phase2-types.txt#L4073) · original [proof](P21481/ModesLemma.lean#L9) · [type](verification/phase1-types.txt#L807) |
| **Corollary 5.7 · Preliminary rigidity**<br>`cor:preliminary` | linear-stability.tex 130 | `preliminary_rigidity` · **[stronger proof](P21481/GrowthLinearEstimates.lean#L76)** · [type](verification/phase2-types.txt#L8368) · original [proof](P21481/PreliminaryRigidity.lean#L13) · [type](verification/phase1-types.txt#L814)<br>`exact_critical_rigidity` · **[stronger proof](P21481/GrowthLinearEstimates.lean#L96)** · [type](verification/phase2-types.txt#L8393) · original [proof](P21481/PreliminaryRigidity.lean#L51) · [type](verification/phase1-types.txt#L851) |
| **Lemma 6.1 · Reflection of cones**<br>`lem:reflection` | cone-reflection.tex 24 | `cone_reflection` · [proof](P21481/ConeReflection.lean#L14) · [type](verification/phase1-types.txt#L872) |
| **Lemma 6.2 · The least dimension**<br>`lem:least` | spectrum.tex 43 | `least_dimension` · **[stronger proof](P21481/DimensionBL.lean#L39)** · [type](verification/phase2-types.txt#L5492) · original [proof](P21481/LeastDimension.lean#L15) · [type](verification/phase1-types.txt#L899) |
| **Proposition 6.3 · Splitting the axes**<br>`pr:split` | spectrum.tex 117 | `axis_splitting` · **[stronger proof](P21481/DimensionBL.lean#L17)** · [type](verification/phase2-types.txt#L5478) · original [proof](P21481/AxisSplitting.lean#L17) · [type](verification/phase1-types.txt#L938) |
| **Lemma 6.4 · The short plane**<br>`lem:short-plane` | short-plane.tex 10 | `short_plane` · [proof](P21481/ShortPlane.lean#L15) · [type](verification/phase1-types.txt#L957) |
| **Corollary 6.5 · Two scales at infinity**<br>`cor:cylinder` | profiles.tex 28 | `cylinder_of_liouville` · **[stronger proof](P21481/CylinderIntrinsic.lean#L12)** · [type](verification/phase2-types.txt#L2588) · original [proof](P21481/CylinderOfLiouville.lean#L15) · [type](verification/phase1-types.txt#L983) |
| **Proposition 6.6 · Realizing fast growth**<br>`pr:fast` | fast.tex 10 | `realize_fast` · **[stronger proof](P21481/FastDirichlet.lean#L20)** · [type](verification/phase2-types.txt#L6560) · original [proof](P21481/RealizeFast.lean#L14) · [type](verification/phase1-types.txt#L1011)<br>[Dirichlet proof](P21481/DirichletProof.lean#L13) · [type](verification/phase2-types.txt#L6557) · [proof outline](PHASE2.md#dirichlet-existence) |

## Transport and the median

| Result | Source | Lean |
|---|---|---|
| **Proposition 7.1 · A bounded example with a missing ray**<br>`pr:ray` | ray.tex 16 | `ray_realization` · [proof](P21481/RayRealization.lean#L17) · [type](verification/phase1-types.txt#L1039)<br>`rayDomain_frontier` · [proof](P21481/RayFrontier.lean#L22) · [type](verification/phase1-types.txt#L1058) |
| **Lemma 7.2 · Rigidity of the contact set**<br>`lem:contact` | range.tex 94 | `contact_rigidity` · **[stronger proof](P21481/RangeClosed.lean#L50)** · [type](verification/phase2-types.txt#L1743) · **[from the law](P21481/RangeFromLaw.lean#L43)** · [type](verification/phase2-types.txt#L4843) · original [proof](P21481/ContactRigidity.lean#L20) · [type](verification/phase1-types.txt#L1060) |
| **Corollary 7.4 · Two families of contours**<br>`cor:contours` | contours.tex 7 | `quantile_contour_properties` · **[stronger proof](P21481/RangeClosed.lean#L63)** · [type](verification/phase2-types.txt#L1759) · **[from the law](P21481/RangeFromLaw.lean#L57)** · [type](verification/phase2-types.txt#L4862) · original [proof](P21481/ContourProperties.lean#L12) · [type](verification/phase1-types.txt#L1077)<br>`boundary_contours` · **[stronger proof](P21481/RangeClosed.lean#L80)** · [type](verification/phase2-types.txt#L1783) · **[from the law](P21481/RangeFromLaw.lean#L75)** · [type](verification/phase2-types.txt#L4888) · original [proof](P21481/BoundaryContours.lean#L14) · [type](verification/phase1-types.txt#L1101) |
| **Corollary 7.5 · The inverse scale**<br>`cor:inverse` | inverse-scale.tex 11 | `inverse_slope_scale` · [proof](P21481/InverseSlopeScale.lean#L11) · [type](verification/phase1-types.txt#L1128)<br>`inverse_rank_scale` · **[stronger proof](P21481/RangeClosed.lean#L97)** · [type](verification/phase2-types.txt#L1809) · **[from the law](P21481/RangeFromLaw.lean#L93)** · [type](verification/phase2-types.txt#L4915) · original [proof](P21481/InverseRankScale.lean#L13) · [type](verification/phase1-types.txt#L1145) |
| **Proposition 7.6 · Flatness of the support**<br>`pr:flat` | inverse-scale.tex 36 | `support_flatness` · **[stronger proof](P21481/RangeClosed.lean#L109)** · [type](verification/phase2-types.txt#L1827) · **[from the law](P21481/RangeFromLaw.lean#L106)** · [type](verification/phase2-types.txt#L4935) · original [proof](P21481/SupportFlatness.lean#L15) · [type](verification/phase1-types.txt#L1164)<br>`flat_optimal` · [proof](P21481/FlatOptimal.lean#L14) · [type](verification/phase1-types.txt#L1184)<br>`no_stronger_flatness` · [proof](P21481/FlatStrict.lean#L10) · [type](verification/phase1-types.txt#L1204)<br>`quadratic_separation_interior` · **[stronger proof](P21481/RangeClosed.lean#L122)** · [type](verification/phase2-types.txt#L1846) · **[from the law](P21481/RangeFromLaw.lean#L120)** · [type](verification/phase2-types.txt#L4954) · original [proof](P21481/QuadraticSeparation.lean#L11) · [type](verification/phase1-types.txt#L1209) |
| **Theorem 8.1 · The tangent at the median**<br>`th:tangent` | tangent.tex 13 | `median_tangent` · **[stronger proof](P21481/MedianLinearEstimates.lean#L12)** · [type](verification/phase2-types.txt#L8405) · **[from the law](P21481/TangentLinearEstimates.lean#L10)** · [type](verification/phase2-types.txt#L8627) · original [proof](P21481/MedianTangent.lean#L13) · [type](verification/phase1-types.txt#L1226)<br>`median_tangent_relative` · **[stronger proof](P21481/MedianLinearEstimates.lean#L45)** · [type](verification/phase2-types.txt#L8457) · **[from the law](P21481/TangentLinearEstimates.lean#L39)** · [type](verification/phase2-types.txt#L8679) · original [proof](P21481/MedianTangent.lean#L63) · [type](verification/phase1-types.txt#L1278) |
| **Theorem 8.2 · Small density contrast**<br>`th:contrast` | tangent.tex 41 | `median_contrast` · **[stronger proof](P21481/MedianLinearEstimates.lean#L107)** · [type](verification/phase2-types.txt#L8526) · **[from the law](P21481/TangentLinearEstimates.lean#L82)** · [type](verification/phase2-types.txt#L8746) · original [proof](P21481/MedianContrast.lean#L33) · [type](verification/phase1-types.txt#L1337) |
| **Corollary 8.3 · Vanishing lower mean oscillation**<br>`cor:oscillation` | tangent.tex 119 | `median_oscillation` · **[stronger proof](P21481/MedianLinearEstimates.lean#L75)** · [type](verification/phase2-types.txt#L8504) · **[from the law](P21481/TangentLinearEstimates.lean#L65)** · [type](verification/phase2-types.txt#L8723) · original [proof](P21481/MedianOscillation.lean#L14) · [type](verification/phase1-types.txt#L1387) |

## Cones and the plane

| Result | Source | Lean |
|---|---|---|
| **Theorem A.1 · Shape of the cone**<br>`th:cone-shape` | cones.tex 7 | `cone_shape` · [proof](P21481/PrescribedCone.lean#L14) · [type](verification/phase1-types.txt#L1431) |
| **Theorem B.1 · Planar logarithmic asymptotics**<br>`th:planar` | planar.tex 10 | `plane_log_asymptotic` · **[stronger proof](P21481/PlaneLinearEstimates.lean#L38)** · [type](verification/phase2-types.txt#L8586) · original [proof](P21481/PlaneLogAsymptotic.lean#L12) · [type](verification/phase1-types.txt#L1461) |
| **Lemma B.2 · The planar Green identity**<br>`lem:plane-green` | planar.tex 128 | `plane_green` · **[stronger proof](P21481/PlaneLinearEstimates.lean#L15)** · [type](verification/phase2-types.txt#L8561) · original [proof](P21481/PlaneGreen.lean#L12) · [type](verification/phase1-types.txt#L1490)<br>[Local section](P21481/InteriorSectionLocal.lean#L18) · [type](verification/phase2-types.txt#L8855) · [open estimate](PHASE2.md#nonlinear-interior-regularity)<br>[Depth and slopes](P21481/SectionUniformBounds.lean#L12) · [type](verification/phase2-types.txt#L8924)<br>[Compactness](P21481/SectionCompactness.lean#L12) · [type](verification/phase2-types.txt#L9002)<br>[Limit mass bounds](P21481/SectionCompactnessMass.lean#L12) · [type](verification/phase2-types.txt#L9115)<br>[Strict convexity and constant limit](P21481/SectionStrictCompactness.lean#L12) · [type](verification/phase2-types.txt#L9207)<br>[Uniform sections](P21481/SectionUniformCut.lean#L14) · [type](verification/phase2-types.txt#L9331)<br>[Section volume](P21481/SectionUniformVolume.lean#L13) · [type](verification/phase2-types.txt#L9511)<br>[Blow-up limit](P21481/SectionConstantBlowup.lean#L11) · [type](verification/phase2-types.txt#L9658)<br>[Successive replacements](P21481/SectionFrozenDifferences.lean#L10) · [type](verification/phase2-types.txt#L9779)<br>[Common chart](P21481/SectionNormalizedReplacements.lean#L10) · [type](verification/phase2-types.txt#L9905)<br>[Second quotients](P21481/SectionSummableQuotients.lean#L11) · [type](verification/phase2-types.txt#L10093)<br>[Conditional Hessian limit](P21481/SectionReplacementLimit.lean#L11) · [type](verification/phase2-types.txt#L10227)<br>[Elliptic limit and inner ball](P21481/SectionScaledLimit.lean#L11) · [type](verification/phase2-types.txt#L10407)<br>[Identifying the Hessian](P21481/SectionHessianLimit.lean#L11) · [type](verification/phase2-types.txt#L10586) |
| **Corollary B.3 · Transverse growth in the plane**<br>`cor:planar-transverse` | log-balance.tex 133 | `plane_transverse_corollary` · **[stronger proof](P21481/PlaneLinearEstimates.lean#L56)** · [type](verification/phase2-types.txt#L8601) · original [proof](P21481/PlaneTransverseCorollary.lean#L19) · [type](verification/phase1-types.txt#L1530) |

## Beyond the 39 results

**Transport uniqueness** · `introduction.tex` lines 319–323 · [Proof](P21481/RankDataUnique.lean#L13) · [Type](verification/phase2-types.txt#L4501) · [Argument](PHASE2.md#transport-uniqueness).

**Transport existence** · Same passage · [Finite targets](P21481/FiniteRankTransport.lean) · [Arbitrary laws](P21481/RankTransportExistence.lean#L36) · [Type](verification/phase2-types.txt#L4685). [Inverse maps under absolute continuity](P21481/RankPotentialLaw.lean).

[Remark 7.3 · Continuation of the potential](REVIEW.md#continuation-of-the-potential) appears in `range.tex` at line 149 (`rem:extension`).

- `normalized_cut_mass` · [proof](P21481/CutNormalization.lean#L44) · [type](verification/phase1-types.txt#L1574)
- `cut_density_mass` · [proof](P21481/CutNormalization.lean#L28) · [type](verification/phase1-types.txt#L1581)
- `exposed_cut_growth` · [proof](P21481/CutGrowth.lean#L13) · [type](verification/phase1-types.txt#L1589)
- `exterior_hessian` · [proof](P21481/ExteriorHessian.lean#L29) · [type](verification/phase1-types.txt#L1622)
- `ray_continuation` · **[stronger proof](P21481/RayClosed.lean#L10)** · [type](verification/phase2-types.txt#L1862) · original [proof](P21481/RayContinuation.lean#L11) · [type](verification/phase1-types.txt#L1625)

The [thin-cylinder example](REVIEW.md#why-does-doubling-fail) in `scale.tex` is proved in [ThinExample](P21481/ThinExample.lean#L12).

## Reproducing the index

From the project root run `python3 scripts/correspondence.py /path/to/unpacked-paper` with the source tree containing `main.tex` and `sections/`. Run `python3 scripts/test_correspondence.py /path/to/unpacked-paper` to test rejection of changed sources. The index checks locations and hashes across the entire Lean project. It cannot decide whether two statements have the same mathematical meaning.

<details><summary>SHA-256 of the main file, statement blocks and linked Lean files</summary>

```text
fac64af1e24f0e0d77958502d7d7fe548ec058771789a0a5d0fa69042333de9a  main.tex
04896b3c29a558a5ba0109599f82ace81d6254b559de5bc51ac0f922096bf102  Lean source manifest (2464 files)
10b5f6546e9b9652ef163e6d42130256b7b7efc3aafa5a1bb4db7075e7536e3c  th:local
4fe7a3a95755649957f8f777b95653258098fdc6cbe78c6a6c0aebee24f987d9  P21481/LongAxes.lean:71
b8c43880d81e882d0dfb774769767939ca0e5cbe12ba0a539c3c53b59a38eebd  th:liouville
71f10d977f90bbd99c559902ef7a00974c96f74a6cf6dda61c86ad0dba744222  P21481/Liouville.lean:17
733ca54e3719b2cad5ae648d39cf8d6f1617ce2e9a8a24255c2543d3868dee19  P21481/ExactDensity.lean:27
cea41b388a81f9877febefd7ba4feaac44648efbaa8631dc672800ceb2c1885f  P21481/RealizeFastDensity.lean:14
1f206fa352c56c97a7abdd8260afc354e07e2694e7c41051c1010f646bd12130  P21481/GrowthThree.lean:14
e2092f1ea79e7462e911293f93df53eec007efd6b177963beadaffa62e3e0ed2  th:unique
4b81118fcd457b6c9fcb5951a19bf329dce20b31047b1008f873f49ac20b3454  P21481/MedianRates.lean:12
4b81118fcd457b6c9fcb5951a19bf329dce20b31047b1008f873f49ac20b3454  P21481/MedianRates.lean:26
92fbeb4eef998e060434af0adb568e7c38ce91ce787d3ee5d24b1b1a28aa4938  P21481/FullSupport.lean:31
af61360fcd38406f3a41ee8c4b10f12cd149b54cce18ea365c813d7e0e065951  th:range
eba7d885f8e0c23937295e529b36497baeeb7c7e770ffd04df788ffcd01d1bcf  P21481/DistributionRange.lean:15
13b93bf3195124d04050c225abf9ef82014f81cc9238628810f3e3d29e3a4bb7  P21481/RangeDimension.lean:35
318857f0547ed3718e580dd039efc6d7d3d92e34d260c7139be1fb22ba22189b  P21481/RealizeNormalDimension.lean:15
d5ce8eab6136ab24f2520d965585f30f244134409368a072be281aeb535f2456  lem:regions
ca73ab8dde194246aa70eb2d9d612cb982ae9f63ba88892327ab1177c07e4300  P21481/ConvexRegions.lean:95
ca73ab8dde194246aa70eb2d9d612cb982ae9f63ba88892327ab1177c07e4300  P21481/ConvexRegions.lean:113
0424c1fe3b14b5e80ad7f32ef936c5fe4e56d5b31ac25ced060976a3d333473f  P21481/GradientRegions.lean:9
0424c1fe3b14b5e80ad7f32ef936c5fe4e56d5b31ac25ced060976a3d333473f  P21481/GradientRegions.lean:17
0424c1fe3b14b5e80ad7f32ef936c5fe4e56d5b31ac25ced060976a3d333473f  P21481/GradientRegions.lean:33
90327c2af479e959570ed525e131920c39db5466adf3dd5d060aee5aa80e0b41  lem:exposed
d071bc86d9dcd854862b27977c205f531ff6c3b1d27594ee23159da595e87129  P21481/OneSided.lean:14
f0e630c74410d686658b971e5d7f0b37baaefab0ce8efe93740b28d3c541cd4f  lem:normal-mass
b05c46a92acdd2acb9431500bc623399a21fc9b9d78ce189b490c4e1578271f2  P21481/JohnMass.lean:15
06a0339f2565dcf018d08058c869b9d7b813df16229af82ed0f3f811c4b24942  lem:compression
724ca0528f7411c44b506205a8b24ed609ab10509c699e8b6970cb6f5bf991dd  P21481/SectionBlowup.lean:13
314870b2c7187df60e5cbd69fde32b3296e4a1e9de4e271faf5650ca419539b8  P21481/Compression.lean:104
49239a9def5d07cd76e46c3e1aaa6d6549dcb85164caaafa16184ccf7becb72b  lem:long
4fe7a3a95755649957f8f777b95653258098fdc6cbe78c6a6c0aebee24f987d9  P21481/LongAxes.lean:63
6c6d7a2f4fe72b17f45f632004f45516497a93f029102e4dd448c6728cf8fe57  th:dimension
15490065612b1be83fd561f54966f672d2ef170a827ae2475f88609e1d1ef6c9  P21481/ContactDimension.lean:17
ef4b855a6a582022b6c5eee073c4a601526c29cff6501aeca0497dd60b69dbfe  lem:views
e6d1ee28976a4e9704731e652f7c3d269589e04eb2f9a3a48d0600a79fd54811  P21481/Views.lean:16
87f94d43eec004350ec8d471e3c2527d7c0bca5e38b74f90e77ce215499e2ef3  P21481/PrincipalViewLaw.lean:11
341b31f01af245ea5e97bca351869c889f0bafe9911855c2e08b14a973f218e0  pr:height-limit
0c889ae1ac5f56548cad6920a4c719bf0a1145ebde0f77b33a222f0a56976883  P21481/OriginalFunctionalLimit.lean:11
463aade5f409985bdfe774e8f980f929c3201c3e4166a18266d5e0039e34166a  P21481/LimitFunctionalBounds.lean:10
a032f92142f774b92ba170c5046d3ac7f2da061c9bc2249a6f8ecbda9419f5b6  P21481/LimitFunctionalAC.lean:16
8373bdc9c75bbf03192ca4335305077d7a224cb8475959f69e51894ac4b86be7  P21481/HeightDissipationAE.lean:14
d764f089af67de43ec270d192541ac064cd433c791bee9c7e54ee34727ffd203  P21481/HeightLimit.lean:13
4f309623a1a269e87f267240a72476daf2292f583843dc31e9916540e1dc4f73  lem:cutoff
f59ab5cdd035b66bcaaaa9a185a0461a712c6fca9ec001eb1a88240a7829e97d  P21481/CutoffLemma.lean:15
04e5a72ddfe05724a78f2786603cffc016bd90ddc7e338646ea9e8ff79b70bc3  pr:project
69d082c796344b1e289f4e021a86e0eea992e527d91fcc3111af1c4c676f38ed  P21481/PhysicalLimit.lean:12
eafec651380dacbe5fe0884e8f8ab32f8dc58cb4b553505033fc54e37799c8ff  P21481/ProjectedEquation.lean:18
cbcc1f106ab9886654f59e3c74dea24dbb232cd61b6c284dde950fb6c46a5f2f  lem:plateau
2d159f342b80b73359c98c4e878f235753cec952d77f7f649677b7f20fbf0958  P21481/PlateauLemma.lean:20
d1e452fe3d3589e91aa1bad7b594aba8e7b7da3565befd6e5d7eaef85553ce90  lem:bl
2d18c75eb63fe8fee237398f23a7c3500e71ffda78e5fcd2bc0a9470964773fb  P21481/VectorVarianceLemma.lean:15
ef9a6dae3611b329a27de8813115cfbafa75ccbb163c5655d3f680b127a4af1a  lem:ball
dd808a18c8a1d56d0f5f80cf0b9a6b0582ade1f2bd3b6aa6c2c1b8426f22f223  P21481/BallLemma.lean:16
91f5c7a65d2b5cd6c04bedc2f02e91b936252ba19dd1348c6fdd04a746f8d566  lem:propagation
90f7e26018bb2a0f1a8bea1c96c35e2d1bdcd0220e218cf0b98b39fac61932a6  P21481/PropagationInHeight.lean:12
fa813feb2cdfc747525675150fb22a770b21bcb59fbe5c2bb8e28e78900ca354  lem:replacement
0c4fa910544fd585286579b93f33b25515245238b4a77f2561295ba7c3d256d7  P21481/ReplacementSupremum.lean:11
cba5737b869dde9df67683aa661da5276428945baf7ed5d40abb81bfd0b7a4c0  lem:modes
aea4b62e3c8dec536ff0be3edd3948c2eea4d818cfc5ce7a4a787070cc56b74d  P21481/ModesGlobal.lean:8
016e7560e4b1c1d8caa6be25be0ab9dcd0f5f2f0272a54c78ef6eb71916e7d4a  P21481/ModesLemma.lean:9
94b4b15a6b0d8343eaaa3602a81228c7e777fb414a78a44d74854e3ee7eb3e6a  cor:preliminary
80fe92d11706d5d7979689d2265bff698478df9b9216a2756dd67b03b0f27cdc  P21481/PreliminaryRigidity.lean:13
80fe92d11706d5d7979689d2265bff698478df9b9216a2756dd67b03b0f27cdc  P21481/PreliminaryRigidity.lean:51
ba3e3df0f71cf215d652af6d4d242730990bf8b509faa273059cb291137828fe  lem:reflection
395be9dbc1da3c278fd8fb5fb07d6562d59381a179a2b07edd03bd6071d7b83c  P21481/ConeReflection.lean:14
047954623f8c54ed020998146ac343f49ebdefd1d0dfc91e060ff1db7db91976  lem:least
ad37a8e33b2295a1c1be7ca4e38eaf32696a49d43406eae7a060636323b8fc40  P21481/LeastDimension.lean:15
0704256bd76f3eb38d421b1e55c479a6f4ec2c7fd41588688fe789d34b444d3d  pr:split
334af4fe3f7d0467332d51220586c11b1729d1731ba4fdf564ce2139c96bffaa  P21481/AxisSplitting.lean:17
08fe923edc8fb5ed6d913c10e1420867bbf446064121b2313e0f56a4f80b8f0d  lem:short-plane
cffb73428f1384b5e5d727d982b2b5b2de4f7d66c37f9f730def9f46b1c08914  P21481/ShortPlane.lean:15
38a9bb68c04d9bb3fb4f7adfcd2af7676baa1384d77e39689465e0b1f7d6f6a4  cor:cylinder
0768093dcd16679749dd68bc24fc6dd26bcad2ad93aa6a8024150e38b89f4f16  P21481/CylinderOfLiouville.lean:15
a0dcbed97dac605bf1db23e84fe27312a0c871177a2f84b62d48cf87835bd380  pr:fast
bccb44c5650431f346deb1cdd87fd21915c92c1c8632433c98b3fbd2291112ab  P21481/RealizeFast.lean:14
06a8446e2764ac7d97fba86ad8ca060472d3f23b9612adec1e745d149a3a7021  pr:ray
1ac3ef31bef9986acdeb58baf71e1dbe900cfd47f0c9fb278265bb8afe72e12a  P21481/RayRealization.lean:17
75560476a9d845cc4a6c8d83885bb05f5eb2938991c4d105d632402260e3ef7c  P21481/RayFrontier.lean:22
22609ab1296693e36efe19d65966f026ffe5a5295e748c6c12e741b70e40b20b  lem:contact
1e9fb1cd9a57ee68646fa917e704431cbb022a7c4973461caa7e487371ceccf7  P21481/ContactRigidity.lean:20
d8a2cf74a579596cc1a4c4e2806ed81f204f4321193eccac1a74e43df138c569  cor:contours
a5b304b7ba72f3185f9b15de557c3d2b128a31d55b6341150c1b6d7717f89f3b  P21481/ContourProperties.lean:12
feb8a0c5b478d2f3ba5470e23709b19b0673479370e551b7200f0c4630d11dfa  P21481/BoundaryContours.lean:14
09b043600f6163c3905ca960ee1ad861f54f3a79909df266bef0759c928116ac  cor:inverse
35a95017d5153aaef794985fc20ec0b787decbdb7d247c68e05306e849b797d0  P21481/InverseSlopeScale.lean:11
aa7c10083d2c0164d34a58b006e42f251aeb1449eebc6506de2945c04df11829  P21481/InverseRankScale.lean:13
7842970d5f33b811f5e394cbf890d9b7938702d7e83005a04ec0a4b835ea61e1  pr:flat
90b4c164e894ec82bb1b42e732d939283f4d00057ffda9e436d7cdbf190d9e50  P21481/SupportFlatness.lean:15
b6e4ef929b0d889e039d18089b8d6799bec2dfb9f3f30de3820dadea8ae7e02d  P21481/FlatOptimal.lean:14
b49294e8c9e0494ae61c7a5a352bba1d9adc9a109eadfd29801be1e6836cab7a  P21481/FlatStrict.lean:10
d984c436c7aec03bbe3aefadb70e03597412c8a5eb5eae4fccee0777a0a3984b  P21481/QuadraticSeparation.lean:11
c1c11c892af8921ece73cff56176f1b4e43c5b8732cb602513c5c30c34265dbd  th:tangent
db67a0153cae2ffdb401b06253181ff9325f3dd1a8a8307e1c4fb0e3e1387dbb  P21481/MedianTangent.lean:13
db67a0153cae2ffdb401b06253181ff9325f3dd1a8a8307e1c4fb0e3e1387dbb  P21481/MedianTangent.lean:63
8486fbc7aed5270a09bb12725c078e3a75d804e2062a4216919f02d2e553958c  th:contrast
acc6cdf4a9c00b42597508a0c981e452fbaa441b0083891e49e20a2f1479e708  P21481/MedianContrast.lean:33
e21512f9ddf764c12583b1a8ee5d1b2d3317de3ed8df390e3514c707930b27d9  cor:oscillation
4d598295ba42f0e84c405e3fff427789c16cd9d497b4c130945e40da8eb0d546  P21481/MedianOscillation.lean:14
a62a7179d3959d91036316fdcf79688e1438f90e1683bc5ba5c83050fb2c9b07  th:cone-shape
8d32a559bf45ae8affe2db4cfb923708d5966b72b75b57826f67fd9d2e73d5c2  P21481/PrescribedCone.lean:14
ad511d1aae5da392bdd536f3b57f7f12bff2002f78c68b9edb1010f7fb5a76cd  th:planar
5ab145c0186123a0a3b5c4ea57b9e32faf07e33d76396047c88201be70b26a6c  P21481/PlaneLogAsymptotic.lean:12
12943408078f536d0c06903983a9339f497d0cf7e684ccd49347279de6a0df78  lem:plane-green
81fb925d0ee4bf759731498933f1f28257466726ee8e966f62a91354809eff54  P21481/PlaneGreen.lean:12
5a4f8c63493868a1137d45042a1964be76074c6f53f29725fdd99dc8a9674d60  cor:planar-transverse
b602aec03f1843f15354369a0173580fedce00390d25367be35435efc35e4b59  P21481/PlaneTransverseCorollary.lean:19
11fda2837dc855802b65a17522d36fa3c0e1ab01243b02f42062084aa8e430f7  sections/compression.tex
f9df1d8a8e9341a8b415a39c42dd92c0de54260095ce3f625f96b7a875d98225  sections/cone-reflection.tex
71c593f0c565049f17845156ef7f3b6cc52adc54987d58a0e967df19e01db874  sections/cones.tex
2ad3174d8741e81a1c5ed8abd9fa4bde020027927fb600ce56c5cc18497b4baf  sections/contact.tex
3ac0714fcf5b03bf61bf47dd6656001e6f334b8d5bc72d59a5c809b708fa4bd8  sections/contours.tex
e0d2f868eaac9d53d2eb28532aa9c263e02ad8394e3589dd2d0b51788d909a86  sections/declaration.tex
3b72f23a3486e2f21b4c6d8724e43a249582727bc6d98819404f2ab1084b00de  sections/fast.tex
d63b63d6e478b3f82c1963b81f61ca8b2a5a929ec76f66cca325695101a7d3f9  sections/gap.tex
a57cc31d017cba531ca3689c920d53402b9f724caed3bae2f0844464a2c674a5  sections/gauge.tex
27238a7e6c4095303623200a7f7fe89423d5cb98480847cc9f03ff84a419519d  sections/height-limit.tex
1e92c2aa8faf15939018d021e0de096ed6d8abef7afef748f6c2f49244687884  sections/height.tex
2d8166bbbbd934f965cf29a471950c1e836b1943fcbcde5dc52e5bd0ddff742a  sections/introduction.tex
a9d4e627c571ff04ff541252f45bfeb48b0e7b9b20c1d6a3f5d0a102a4d477d2  sections/inverse-scale.tex
49142252c1b54a84045f2ae09910e08844cab4ed3fb9433b1dd395d3dc7b2c78  sections/linear-stability.tex
af81b4fe84df61b0c6b6fe2bd524845580a481ebdc69bc4ed1721fc39b046769  sections/log-balance.tex
1312c9d7ca1d48c72bd540b06df1ceb6a9d8e29bea48f899869659137c2a604a  sections/long-axes.tex
016ec91e83fc9a3ef706594927e082e7535891ab6794f0af8e4e2573258ab5fa  sections/monotonicity.tex
4bc427c65326e340b74fbf6d88aa8ec5cdb546d1d9e47126cc059b3d9621a4e2  sections/planar.tex
c510820dbad5a8e14b3a1899750d790a9915785338b968f9fc4d7079362d06c0  sections/profiles.tex
f3837dfcfbf99e57cc8626ee72a01562bd040454e86818ad221ee6ad23c41213  sections/projected-law.tex
08cee589297a078be6f6befa1a3b81af23a86515a0d42bdab847091b7b4b4fa0  sections/projection.tex
afaa5788889b846054dbd11066ede3e9ec15b5ce692f889ae47770c4eba6648b  sections/range.tex
1e0efbd135b5bcccaa8c8593fe53dfd70ef32178d021587ca05abaec00073276  sections/ray.tex
fac9829fef23ee1d9b31d8f429f9e83d8ec7700e8a60a7f60c1bab47746bfeee  sections/references.tex
2b3d4a710f7401a5640a85fb4216591aff28b035823ea4cc11b0364b016b3c64  sections/scale.tex
933e8dddde7659014965429c4f84ab21cdad3aec70190ce04b1366b99509350a  sections/short-plane.tex
04e9e433a58e9ba33a4d04d39c1ec275c544b075af3fab4dfcf58f6e874e6171  sections/spectrum.tex
4d243527ff144fad0ab56d79713ec825c142bdbc1976de6b31b72af6b1997213  sections/tangent.tex
b8412d36c991429ab2c7b6cd0251f6ca0e397eb1c978644e23bf19827d5e27ef  sections/uniqueness.tex
5b8bf76822bd2eac7892e934bfbec075439b3e33d816c8e58587c24fc1faca01  sections/variance.tex
```

</details>
