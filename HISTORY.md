# Development history

These notes describe earlier stages. See the [current results](README.md) and [phase 1 verification](verification/STEP12.md).

Partial formalization of [A singular Monge–Ampère equation and the center-outward median](https://arxiv.org/abs/2612.45031) · arXiv:2612.45031. Local regularity and [prescribed normal cones](P21481/PrescribedCone.lean) are proved. The phase 1 transport and [range theorem](P21481/DistributionRange.lean) use the external inputs listed in Claims.md. Global classification and several corollaries remain open. See [Claims.md](Claims.md) for the current statement inventory. See ROADMAP.md. Run lake build with Lean 4.34.1.

## Local regularity theorem proved

[P21481.local_regularity](P21481/LongAxes.lean) proves [LocalRegularity](P21481/Reduction.lean) for d ≥ 2 under [ComparableMA](P21481/Comparison.lean). This includes differentiability at zero, the tangent-plane remainder of order 1+1/d, the bound of order 1/d for every subgradient after subtracting the tangent slope, and matching upper and lower diameter bounds on closed rank balls. [Axiom report](verification/local-regularity-axioms.txt) and [source manifest](verification/local-regularity.sha256).

The development notes below record intermediate results in chronological order.

## Differentiability at the singularity

[central_differentiability](P21481/Central.lean) proves the first assertion of th:local under the original two-sided full measure comparison. On any open convex neighborhood of zero the supporting slope at zero is unique and gives the Fréchet derivative. The argument first subtracts a supporting plane and restricts to a smaller closed ball. Dilation preserves the slope sets and multiplies radial mass by the radius. The unit theorem below and compact convergence of slope regions finish the proof.


## Singleton theorem on the closed unit ball

[unit_singleton](P21481/UnitSingleton.lean) proves that a continuous convex potential normalized by u(0) = min u = 0 has exactly one supporting slope at zero under the two-sided Alexandrov comparison on the open unit ball. The proof uses no differentiability or measurable selection of slopes.

For a possible second slope, [segment_upper](P21481/SegmentUpper.lean) bounds the volume of the conjugate section at height t by C t log(e/t). Set g(x) = u(2x) − 2u(x). Testing a supporting slope at 2x places every slope at a point with g(x) ≤ t in this section. For r = 2⁻⁽ⁿ⁺¹⁾ and t = c r/n with c small, the lower mass comparison leaves at least half the radial mass of the r-ball above that threshold.

Write F(r) for the integral of u on this ball against the singular measure divided by r². Dilation gives the integral of g as 2r²(F(2r) − F(r)). Thus F(2r) − F(r) ≥ c/(4n) eventually. Summing contradicts nonnegativity. See [average_drop](P21481/Drop.lean) and [Harmonic](P21481/Harmonic.lean). The original reciprocal-integral argument has separate partial results in [Reciprocal](P21481/Reciprocal.lean).

## Verified steps
- P21481.local_rates (namespace P21481, file Local.lean). For a normalized potential, a power bound on all small conjugate sections gives the two pointwise bounds of introduction.tex, eq:localrate, at slopes with norm product at most the height cutoff.
- Source archive SHA-256 d9196e06c70c01383e54853d45eb64296fa999d3eb3ad03efc15304085d8c20d. Lean proofs developed with Codex.
- Cutoff.lean removes the height restriction by shrinking any offending slope into the last bounded section.
- Regions.lean proves compactness and Hausdorff convergence in uniqueness.tex (lem:regions) for closed locally bounded relations with nonempty central fiber.
- Ray.lean proves the quadratic positivity and block determinant in ray.tex (eq:HessianH and eq:detH), and the four-dimensional density factor decreases from 1 to 1/25. The actual Hessian computation and transport map remain open.
- Diameter.lean obtains the matching lower bound from linear mass growth using Haar volume of closed balls. Together with the section estimate this yields the sharp two-sided diameter rate for closed rank balls.
- Derivative.lean gives the zero Fréchet derivative under the section estimate and nearby existence of supporting slopes.
- Contact.lean proves the disk test and transverse estimate, then separately excludes equality in the dimension bound given the two tube volume estimates with vanishing error. Blow-up and construction of the comparison sets are open.

[Statement inventory](Claims.md) lists 39 results in source order. The one-sided localization lemma is proved in OneSided.lean.
- Support, Graph and ConvexRegions prove the first sentence of lem:regions for a convex potential on the open unit ball, including all radii below one. Support uses strict epigraph separation and Riesz representation.
- Radial proves eq:source gives mass r on both open and closed rank balls. Comparison derives the required linear bounds on region volume from the full Alexandrov comparison on Borel sets.
- Normalize transports slope images, volume and diameter under subtraction of a supporting plane.

## Main local reduction

[Reduction.lean](P21481/Reduction.lean) gives the full target LocalRegularity and proves local_of_section_estimate. Its analytic input, SectionEstimate, is uniform in small heights for each normalized potential. The bound includes height zero, so it also requires the singleton result. The proof does not assume differentiability, slope existence, or a ball mass estimate separately.

## Rank zero

- Sections.lean establishes compact convex sections and slab constraints from a segment of minima.
- Packing and Boundary prove the O(t) boundary contribution in uniqueness.tex by a finite covering and disjoint translates. If a unit maximizing rank has inner product above 1/2 with e, adding 2t e takes its slope out of the section. Copies of this exit layer spaced by 2t e cannot intersect by convexity. At least 1/t copies fit in a fixed ball.
- Inverse.lean derives the inverse image mass and conditional law under almost sure uniqueness of the corresponding rank. RankUnique and Conjugate establish this hypothesis for the transport law in Transport.
- Slab, Annulus and Dyadic prove the interior radial slab bound C t log(e/t) by a scaled translation estimate on each annulus. Contract covers the midpoint image by boundary slopes and slab slopes, with the exact volume factor.

## Reproduction

Run `python3 scripts/audit.py` at the repository root with Python 3.10+ and the pinned Lean toolchain. The script builds the import root, checks the module graph and compares public theorem names with the results of Lean's axiom inspection. It expects the project's current convention of one direct import per module and public theorem declarations starting at column one in namespace P21481. The source scan is a supplementary check.

[Source manifest](verification/central.sha256) and [axiom output](verification/central-axioms.txt) refer to [the differentiability milestone](https://github.com/Alex-Sanchez-666/singular-monge-ampere-lean/commit/7293c3b94810e0a3681a1c463bf7ef4759542ef4). To inspect the recorded output with this script, use the corresponding source snapshot. These files document a clean dependency-ordered Lean build with the pinned Mathlib and 136 theorem checks. They do not certify semantic correspondence or independent kernel replay.

## Long and short axes

[AxisCounts](P21481/AxisCounts.lean) proves the final exponent comparisons in lem:compression and lem:long. A uniform small-scale inequality implies 2k ≤ d+1, while the cap and strip bound at all sufficiently large scales implies 2k ≥ d+3.

## Median under local density bounds

[median_of_density](P21481/Density.lean) proves the singleton conclusion of th:unique under the local density hypothesis. Start with a finite convex potential on the open unit ball and a measurable transport map selecting a supporting slope almost surely under the radial law. Its pushforward has a density bounded above and bounded away from zero almost everywhere on an open neighborhood of the central fiber. Existence of this transport is an input.

[Conjugate](P21481/Conjugate.lean) proves that the dual potential is 1-Lipschitz and reverses supporting pairs. [RankUnique](P21481/RankUnique.lean) uses Rademacher’s theorem to recover a unique rank almost everywhere. [Transport](P21481/Transport.lean) derives the inverse mass identity and conditional law. [Median](P21481/Median.lean) transfers the local measure bounds to Alexandrov comparison, then applies central differentiability.

MedianRates below proves the sharp rate. The global homeomorphism is open. [ShearComparison](P21481/ShearComparison.lean) gives the slope-image comparison for the compression argument.

The [median manifest](verification/median.sha256) and [axiom report](verification/median-axioms.txt) cover 46 Lean modules plus the root and 165 public theorem checks. These record compiler verification and axiom dependencies. Independent kernel replay has not been performed.

## Convex support

[median_of_convex_support](P21481/ConvexMedian.lean) proves the other singleton assertion of th:unique for a convex set of full target probability with two-sided density bounds on each bounded piece. The proof works without assuming openness. As above, the measurable transport selection is given.

[ConvexSupport](P21481/ConvexSupport.lean) transfers almost sure selection to a dense set of ranks. Compactness supplies one supporting slope in the target closure at each rank. Monotonicity along a separating direction then puts every slope in the closure. The boundary is Haar-null, so local density bounds give full Alexandrov comparison on the half-radius ball.

The [convex support manifest](verification/convex.sha256) and [axiom report](verification/convex-axioms.txt) cover 48 modules plus the root and 170 public theorem checks.

## Geometry of small sections

[LevelTest](P21481/LevelTest.lean) proves the level test before linear rescaling. [PolarInclusion](P21481/PolarInclusion.lean) proves the polar inclusion used in one-sided localization by minimizing a tilted function on the compact section closure.

[ZeroCone](P21481/ZeroCone.lean) proves the uniform sublevel estimate on compact sets of polar directions. [SectionWidth](P21481/SectionWidth.lean) deduces that the shortest semiaxis divided by the height tends to infinity, assuming a ball in the polar cone of the zero set and the enclosing strip from John normalization. The radial case is addressed below.

## Derive extremality at zero and reduce polar interior to localization

[ZeroExtreme](P21481/ZeroExtreme.lean) excludes symmetric zeroes by bounding the mass of the slope region inside a thin strip. [ExtremePoint](P21481/ExtremePoint.lean) deduces extremality at zero. Finite compact convex patches avoiding zero enclose the spherical zeroes. Separation and Krein–Milman then give a polar ball if all nonzero extreme points are on the sphere.

[LocalizedWidth](P21481/LocalizedWidth.lean) combines the argument with the section width bound. The radial localization step is proved below. The import root and 184 theorem reports passed for 58 modules.

## Connect exposed points to the shortest axis and verify tilt bounds

[ExposedTest](P21481/ExposedTest.lean) uses a positive quadratic perturbation to test linear inequalities on exposed points. [ExposedDensity](P21481/ExposedDensity.lean) shows that any closed set containing the exposed points of a compact convex set contains all its extreme points. Thus [ExposedWidth](P21481/ExposedWidth.lean) requires localization only for exposed points and the enclosing strip bound.

[ExposedTilt](P21481/ExposedTilt.lean) proves sphere positivity, the depth bound and shrinking in the exposing direction. [Coordinates](P21481/Coordinates.lean) proves the transformation of supporting pairs, sublevels and slope images under paired linear equivalences. See VolumeFactor.lean for the slope Jacobian.

The root and [194 public theorem reports](verification/exposure-axioms.txt) passed with 64 modules.

## Prove interior localization by packing translated polar patches

[InteriorLocalization](P21481/InteriorLocalization.lean) excludes an exposed zero in a nontrivial zero set if the Alexandrov measure has both local density bounds in a ball about that zero.

The argument avoids ellipsoid normalization in this step. Let e be the proposed exposed point and a another zero in the negative tilted section S. Take the half-size copy of S centered at the midpoint of e and a. Secants to three points put its slope image, scaled by 1/32, in a closed polar patch of width H/2 in the pairing with a−e. Lower comparison gives that patch a fixed fraction of the volume of S. As the exposing width shrinks, arbitrarily many disjoint translates fit in the polar of S scaled by H/2. The polar inclusion and upper comparison bound their combined volume by a fixed multiple of the volume of S.

[SectionPacking](P21481/SectionPacking.lean) records the quantitative contradiction. The closed patch makes the finite union measurable even for slope images measured by outer volume.

## Prove uniform section width from the singular measure comparison

[RadialLocalization](P21481/RadialLocalization.lean) obtains the exposed point condition for a truncation strictly inside the comparison neighborhood by comparing the radial density to positive constants away from zero.

[radial_section_width](P21481/RadialWidth.lean) now derives the translated ball property for K_t/t directly from normalized convexity and full Alexandrov comparison. For every M > 0, every strip containing the truncated dual section K_t has half-width at least M t for all sufficiently small t. This proves the width step without auxiliary geometric hypotheses. The upper bound on the diameter is still open.

The updated import root and 213 public theorem reports passed for 75 modules.

## Prove one-sided localization including boundary contact

[one_sided_localization](P21481/OneSided.lean) proves lem:exposed of scale.tex. A convex function finite on D represents the extended-valued potential with value +∞ off D. The slope inequalities quantify only over D. The upper density bound is local at e. The lower bound may depend on the compact set inside U. Both comparisons are tested on open subsets. The argument requires no lower bound in an entire neighborhood of e.

Choose a second zero in U and approach e along the segment. The midpoint of e and a fixed nearby zero lies in U even when e belongs to its boundary. [TransferLower](P21481/TransferLower.lean) contracts the inner copy about that midpoint into a compact ball in U. The contraction factor is uniform in the tilt parameter, so the packing contradiction still applies.

The [source manifest](verification/one-sided.sha256) and [axiom report](verification/one-sided-axioms.txt) cover 77 modules plus root and 218 public theorem checks. The diameter upper bound and the remaining main results are open.

## Prove uniform two-sided mass bounds for normalized sections

[UniformMass](P21481/UniformMass.lean) proves the bounds of lem:normal-mass for every paired normalization satisfying the inner and outer ball inclusions. The constants are displayed before division by fixed ball volumes. The height cutoff is uniform in the maps. RankWidth uses the strip estimate to fit the test balls inside the comparison region. MassGeometry tests slopes on a half-radius ball by maximizing on the compact rank domain. This gives the reverse inequality without the integrated variation estimate.

SingularPolar proves the radial integration formula and EllipsoidMass computes the angular moment contribution to each test ball. See JohnCoordinates.lean for the geometric normalization. The root audit covers 86 modules and 232 public theorems.

## Identify the Cartesian and angular representations on Borel sets

[CartesianComparison](P21481/CartesianComparison.lean) transfers both original measure inequalities on a test image to the normalized slope measure with coefficient t / |det L|². [PolarIdentity](P21481/PolarIdentity.lean) proves eq:polar on arbitrary Borel sets for the given maps. [NormalizedPolar](P21481/NormalizedPolar.lean) gives the angular pushforward against nonnegative measurable functions. It expands the angular law inside the integral and cancels I(D), without constructing a separate probability measure. The new audit covers 91 modules and 237 public theorems.

## Prove the sharp John ellipsoid inclusions in finite dimensions

[JohnCoordinates](P21481/JohnCoordinates.lean) constructs the linear equivalence and normalized center in eq:john for every compact convex body containing zero and a positive-radius ball. The inner radius is 1, the outer radius is d and the center has norm at most d.

JohnMax maximizes the absolute determinant over inscribed affine images by compactness. For a point x in the normalized body and a unit vector e along x, JohnTrial shows that (z − h e + h(1 + ⟨e,z⟩)x)/(1 + h + h²) stays in the body on the unit ball. RankDet and JohnUnit give 1 + h‖x‖ ≤ (1 + h + h²)^d. The right derivative at zero gives the sharp bound. No spectral choice of principal axes is made here. The audit covers 97 modules and 244 public theorems.

## Construct paired section coordinates and prove the uniform shortest-axis and mass bounds

[JohnMass](P21481/JohnMass.lean) proves john_mass_and_width from convexity, supporting-plane normalization and ComparableMA. A single truncation radius works for both conclusions. For every W > 0 and all sufficiently small t, every unit e satisfies ‖L* e‖ ≥ Wt whenever the outer John inclusion holds. For every sufficiently small t the theorem constructs L and its center with both sharp inclusions. For each positive scale l it then constructs T and B = L*/l and proves the two inequalities of lem:normal-mass with fixed ball volumes retained. In principal coordinates L* has the same diagonal as L. The construction works without presupposing a diagonal basis. See SectionSplit.lean for the limiting rank split. Root and axiom audit passed for 101 modules and 249 public theorems.

## Construct principal frames and bound the shortest axis of small sections

[SectionSpectrum](P21481/SectionSpectrum.lean) constructs orthonormal frames for small sections under the normalized convex potential and full measure comparison. The diameter lies between twice the longest semiaxis and 2d times that length. Every common positive lower bound m for the axes satisfies m^(d+1) ≤ A t with A independent of t. In particular this applies to the shortest axis.

[PrincipalFrame](P21481/PrincipalFrame.lean) diagonalizes the slope and paired rank maps in the two frames, with coefficients lᵢ and t/lᵢ. [ShortestRate](P21481/ShortestRate.lean) fits the rank image of the unit ball in the ball of radius t/m and uses the determinant product and the upper mass comparison. The audit covers 108 modules and 261 public theorems.

## Extract a proper limiting rank split from critical diameter blow-up

[SectionSplit](P21481/SectionSplit.lean) applies the principal frames to any sequence of small positive heights satisfying t / diam(K_t)^(d+1) → 0. It extracts a single subsequence with converging normalized semiaxes, a rank 0 < k < d, and vanishing ratios of every short axis to every long axis. [ProperSplit](P21481/ProperSplit.lean) uses the shortest-axis estimate to force the last normalized length to vanish. See CriticalHeights.lean for the additional diameter envelope. The audit covers 112 modules and 265 public theorems.

## Select record heights and reduce local regularity to two estimates on one sequence

[SectionBlowup](P21481/SectionBlowup.lean) derives a single sequence from failure of the normalized section estimate. Heights decrease strictly to zero. The ratio t / diam(K_t)^(d+1) tends to zero and diam(K_vt) ≤ v^(1/(d+1)) diam(K_t) for every 1 ≤ v ≤ δ/t. The same truncation radius and subsequence give John coordinates, a proper rank split, vanishing short-to-long ratios and uniform divergence of every semiaxis divided by height.

[AxisReduction](P21481/AxisReduction.lean) applies both estimates to that same sequence and obtains LocalRegularity by contradiction. LongReduction.lean now discharges its compression hypothesis. The root audit covers 120 modules and 274 public theorems.

## Derive the compression power inequality from a comparison region

[CompressionRegion](P21481/CompressionRegion.lean) takes an open comparison region and a shear satisfying the domain, boundary, determinant and contraction conditions of compression.tex. It uses the original measure inequalities on two physical images. ShearMass gives one determinant factor by slope comparison. RadialCompression gives the second factor and the density gain. RadialOpen proves positivity and finiteness before cancellation.

For every such region the resulting bound is a λ^(2n) ≤ λ^(d−1), where a = c η^(2d) / (C (2η)^(d−1)) is independent of λ for fixed η. Compression.lean supplies these regions for one fixed η. The audit covers 128 modules and 283 public theorems.

## Construct the stopping height and open cone comparison region

[StoppingHeight](P21481/StoppingHeight.lean) minimizes height on the prescribed sphere in any nontrivial fiber by compactness of a truncated epigraph. Interpolation proves the first contact property, the upper bound on the whole fiber and v* > 2 under the John outer bound.

[ConeRegion](P21481/ConeRegion.lean) constructs the nonempty strict comparison set and checks its compact closure, exclusion of zero and frontier inequality. [ConeCompression](P21481/ConeCompression.lean) then gives the power inequality assuming domain inclusions, shear determinant, contraction and the upper bound on the sheared tilted potential. See StoppingLimit.lean for the asymptotic stopping-height estimate. The shear estimates are given below. The audit covers 135 modules and 296 public theorems.

## Control the stopping height relative to every short axis

[FiberStop](P21481/FiberStop.lean) constructs a first contact in the short-axis subspace of each principal frame. [StoppingLimit](P21481/StoppingLimit.lean) proves t v* / l_j → 0 for every short axis j. The proof transfers the translated-ball estimate to the actual truncation radius, corrects both endpoints of a short-axis chord by the same point of the John ball and applies minimality. Compactness and the singleton slope at zero give shrinking of all axes.

[StoppingDomain](P21481/StoppingDomain.lean) shows that the paired rank image of any fixed multiple of the stopping ball eventually lies in any prescribed origin ball. A norm contraction then keeps both comparison images there. See ConeCorrection, ShearEquiv, ShearContraction and ShearValue for the shear estimates. The audit covers 144 modules and 307 public theorems.

## Construct the shear and prove determinant, contraction and potential estimates

[FiberLift](P21481/FiberLift.lean) separates the body from an affine hyperplane at twice the fiber radius. [ConeCorrection](P21481/ConeCorrection.lean) combines opposite lifts for each short coordinate using coefficients (4bq ± xᵢ)/2. This yields a linear correction with support and norm at most 8bMdq on the cone.

[ShearEquiv](P21481/ShearEquiv.lean) proves invertibility and the determinant η^d λ^(d−k). [ShearContraction](P21481/ShearContraction.lean) gives the physical norm bound under an explicit adjacent-axis gap. [ShearValue](P21481/ShearValue.lean) uses a supporting slope at the image point and interpolation down to the stopping height. The audit covers 155 modules and 323 public theorems.

## Prove the compression lemma on the common blow-up sequence

[Compression](P21481/Compression.lean) proves lem:compression, 2k ≤ d+1. The theorem uses the normalized convex potential, full measure comparison and the SectionBlowup sequence at an interior truncation. It chooses η before λ. For each 0 < λ < 1, the stopping-domain and axis-gap estimates hold simultaneously at a sufficiently large index. The constructed shear and cone yield the power inequality with a uniform positive coefficient.

[LongReduction](P21481/LongReduction.lean) now derives LocalRegularity from the large-scale cap-versus-strip estimate alone. The audit covers 160 modules and 330 public theorems.

## Bound long coordinates and localize slopes in dilated sections

[LongSection](P21481/LongSection.lean) obtains one constant for all v ≥ 1 from the last positive axis ratio and the diameter envelope. With β = 1/(d+1), [TubeSlopes](P21481/TubeSlopes.lean) proves that normalized ranks r x with ‖x‖ ≤ 1 and every short coordinate of x bounded by v^β/v have all truncated slopes in the height v t section when 0 < r and r M v^β < v. The index threshold can depend on v and r but is uniform in x and the paired map.

The audit covers 165 modules and 337 public theorems.

## Prove concentration on the long subspace by packing disjoint bands

[AngularConcentration](P21481/AngularConcentration.lean) bounds the relative singular radial mass in the paired unit ball where some short coordinate exceeds h times the rank norm in absolute value. For every h and ε positive, this mass is at most ε times the total for all sufficiently large indices, uniformly over paired maps.

[TailPacking](P21481/TailPacking.lean) uses a finite family of maps fixing the first axis and contracting its orthogonal complement by a. On the short-coordinate tail the axis gap bounds the physical norm by 2a times its original value. The determinant a^(d−1) cancels the scale in the density estimate. Each disjoint band therefore carries at least 2^(1−d) times the tail mass. This works even for k = 1. Removing a central ball of relative radius ε/2 yields the directional statement.

The audit covers 174 modules and 347 public theorems. AngularCap below supplies the lower mass bound.

## Prove the uniform angular cap lower bound in paired coordinates

[AngularCap](P21481/AngularCap.lean) proves the cap estimate for the singular radial mass pulled back by the paired rank map. There are ρ,C > 0 such that for each 0 < h ≤ 1, eventually every long unit vector e has relative mass at least C h^(k−1) in the unit ball sector ρ < ‖x‖ < 1, ‖x − ‖x‖ e‖ < h ‖x‖. The threshold is uniform in the center and paired map.

[RankCapMass](P21481/RankCapMass.lean) covers the outer part of the ball outside the short-coordinate tail with 4d patches. A rank-one correction to long-axis scaling sends each patch to a narrow tube around the prescribed ray. The determinant is at least half the scale to power k−1 and the physical norm distortion is bounded uniformly. This finite comparison works for k = 1 as well.

The audit covers 186 modules and 366 public theorems.

## Prove volume growth for the dilated sections

[SectionVolumeGrowth](P21481/SectionVolumeGrowth.lean) proves the volume-v inequality on the common sequence. For a continuous nonnegative potential vanishing at zero with ComparableMA on the truncation, there is c > 0 such that for each v ≥ 1 the normalized section eventually has volume at least c (v^(1/(d+1)))^d.

[RankLower](P21481/RankLower.lean) and [RankUpper](P21481/RankUpper.lean) compare relative rank mass and normalized slope volume on every fixed bounded window. The proof uses concentration to retain half the unit rank mass, dilates by a fixed multiple of v^(d/(d+1)), and applies tube slope inclusion. The audit covers 196 modules and 377 public theorems.

## Bound the central short fiber by eight times the dimension

[CentralFiber](P21481/CentralFiber.lean) proves the fiber-center estimate. For each v ≥ 1, eventually every short vector w with a + w in the normalized section satisfies ‖w‖ ≤ 8d. Here a is the John center at height one.

[FiberInverse](P21481/FiberInverse.lean) takes an exact maximizer on the compact truncation. A violation gives inverse ranks of norm below 5v with pairing against w above one on the entire ball of radius 1/(16v) around a + w/2. [TailNoBall](P21481/TailNoBall.lean) excludes this by concentration and the upper comparison. This proof needs no almost-everywhere gradient selection.

The audit covers 201 modules and 382 public theorems. BoundedDirection below supplies the direction and strip volume.

## Construct a bounded support direction and prove the strip volume bound

[BoundedDirection](P21481/BoundedDirection.lean) chooses a long unit direction e with support at most A on the dilated section, bounds its radius by A R and bounds the volume where the pairing with e is at least −A by B R^(k−1). Here R = v^(1/(d+1)) and A,B are independent of the height and index.

[StripThreshold](P21481/StripThreshold.lean) uses a single lifted coordinate and the slab volume estimate to bound the sum of signed lifts away from zero. [StripTransform](P21481/StripTransform.lean) combines all lifted coordinates with a rank-one determinant estimate to map the strip into a bounded ball. The audit covers 210 modules and 395 public theorems.

## Prove the long-axis lemma and the local regularity theorem

[SectorSlopes](P21481/SectorSlopes.lean) places the slope image of the scaled sector in the strip. [LongAxes](P21481/LongAxes.lean) combines its lower mass with the strip volume bound at the same index. This yields d+3 ≤ 2k, contradicting the compression bound 2k ≤ d+1 on any counterexample sequence.

The root import and axiom audit passed for 213 modules and 400 public theorems. The only dependencies reported for P21481.local_regularity are propext, Classical.choice and Quot.sound. No independent kernel replay is claimed. Three main theorems remain incomplete.

## Prove both median scale estimates from the gradient transport law

[MedianRates](P21481/MedianRates.lean) proves the singleton and sharp diameter statements of th:unique in dimension d ≥ 2 for both density hypotheses. Given a convex potential on the rank ball whose gradient pushes the radial law to the stated density, the diameter of the closed central region is bounded above and below by positive constants times a^(1/d) for all sufficiently small positive a.

[GradientTransport](P21481/GradientTransport.lean) derives the measurable selection and almost-everywhere inverse identities for the gradients. [GradientRegions](P21481/GradientRegions.lean) gives the inverse mass formula, the conditional law and the zero probability of the median. [NormalCollapse](P21481/NormalCollapse.lean) identifies the median with the dual zero set for the normalized potential and proves one direction of normal collapse.

The audit covers 220 modules and 417 public theorems. Existence of the moment-free transport potential is not proved here. The full-support homeomorphism and the converse collapse inclusion remain open.

## Prove uniqueness of the rank at every interior target point

Under the convex support hypotheses and gradient law, InteriorUnique proves
that the dual subdifferential at every point of X is a singleton inside
the open unit ball. NoForwardSupport excludes unit slopes by comparing
a forward ball with a spherical cap. CompactContact applies localization
at a maximum-norm point. This leaves boundary contacts and continuity open.
The root audit covers 230 modules and 433 public theorems.

## Extend the quantile homeomorphism through rank zero

The phase 1 proof of th:unique combines MedianRates with
full_support_homeomorphism. The latter constructs a Lean homeomorphism
and identifies both functions pointwise with the specified gradients.
Its input from Figalli concerns differentiability only away from zero.
See Claims.md for the literature assumptions. The continuity of the
inverse gradient on any open convex support is proved separately by
continuous_interior_ranks. The root audit covers 232 modules and 437
public theorems.

## Prove the contact lemma and identify the exact image of the rank map

For an open convex support X, rank_image proves that F(X) is the unit
ball if the median belongs to X and the ball minus its outer normal cone
otherwise. MedianFiber identifies the ranks whose subdifferential contains
the median. NormalSingleton proves that these ranks have no other output.

The proof continues the potential on its effective domain. Separation of
a forward point outside the closed support gives an interior neighborhood
of a spherical contact. A quadratic perturbation on the compact summand
then handles unbounded contact sets. See Claims.md for the Rockafellar
input. General quantile continuity and the dimension and realization
claims remain open. The root audit covers 248 modules and 463 public theorems.

## Construct the two homeomorphisms for general convex supports

The theorem range_topology proves all topological assertions of th:range.
Both subdifferentials are singletons on their respective open domains.
The quantile gradient is continuous on the whole ball and its median
fiber is exactly the intersection with the normal cone. The two subtype
homeomorphisms identify the maps pointwise in both directions, including
the case in which the median is on the boundary. This uses the McCann
transport and ContactSum inputs listed in Claims.md, without the punctured
regularity hypothesis used earlier for full support.

The sharp dimension restriction and its realization remain open.
The root audit covers 254 modules and 469 public theorems.

## Prove the strict dimension bound for the entire zero cone

Theorem dimension_of_zero_rays proves 2j < d − 1 for the span of any
convex set containing zero whose rays lie in the zero set of an entire
nonnegative convex potential with the singular radial lower mass bound.
A relative disk yields a tube of volume at least a constant times R^j.
Dini convergence of translates on a compact section gives a uniform
o(1/R) bound on the projected slopes throughout a narrower tube. Stretching
along the span gives the upper image volume bound and excludes equality.

This proves the global step in contact.tex. Passing from local data to
an entire limit with the required mass inequality remains open.
The root audit covers 266 modules and 486 public theorems.

## Prove the local contact dimension theorem and normal cone bound

Theorem contact_dimension gives the strict bound 2j < d − 1 for a
normalized potential under the local two-sided mass comparison. Rescaling
space by r^d and height by r^(d+1) preserves the lower mass bound. Along
an ultrafilter at zero the scaled functions have an entire convex limit.
Compactness of supporting pairs and outer regularity transfer the lower
bound on every compact test set. The proof needs no additional weak
continuity hypothesis.

Theorem range_dimension applies the bound to the actual normal cone,
using the contact lemma with its explicit ContactSum input. In dimensions
two and three, low_dimension_full_range proves interiority of the median
and the homeomorphism onto the full rank ball. Realization of the
admissible dimensions remains open. The root audit covers 276 modules
and 502 public theorems.

## Prove both inverse scale estimates in dimensions two and three

The local estimate inverse_slope_scale applies to every supporting slope
after subtraction of the central slope. If the lower bound fails, a second
choice of scale turns the short segments of small slope into a full zero
ray of the limit, contradicting the strict dimension bound.
The transport estimate inverse_rank_scale then gives both bounds for
the norm of F near the median, with the same literature inputs as
range_dimension. The root audit covers 283 modules and 509 public theorems.

## Derive the probability and transport law from an inverse potential

Theorem realize_inverse_potential constructs a convex quantile potential,
proves the gradient pushforward law by the Jacobian formula, and identifies
the singleton median, the dual potential and its gradient on the support.
It requires a bounded convex open support, supporting planes including the
origin, differentiability, injectivity, almost everywhere coverage and
density bounds. RankCoverage reduces the coverage condition to avoiding
a proper linear subspace. The concrete examples still require their own
geometric and derivative proofs. The audit covers 289 modules and 522
public theorems.

## Realize the zero-dimensional median normal cone on the centered ball

For dimension d = n + 1, `ball_realization` uses H(y) = ‖y‖^(n+2)/(n+2) and F(y) = ‖y‖^n y. The Jacobian determinant on the punctured ball cancels the singular radial factor. Removing the null singleton gives the constant probability density on the whole open unit ball. The theorem proves the median, full image, smooth positive constant density, strict convexity of the closure and zero normal dimension. No external transport hypothesis is needed for this example.

Guarded root compilation and dependency audit passed for 297 modules and 537 theorems. Positive-dimensional examples and Liouville rigidity remain open.

## Prove the exact Hessian determinant and smooth density bounds for the missing radius

In dimension d = a + 3 with a positive, take a unit vertical vector e, b = ⟪e,y⟫ > 0 and H = (‖y‖²)^(a+2) / b^a. RayJacobian differentiates H and its gradient. TwoUpdates reduces the Hessian determinant to a two by two determinant without a choice of plane at points on the axis. RayDeterminant and RayNorm prove both identities in (detH). RayDensityBounds and RayDensitySmooth give uniform positive lower and finite upper bounds and smoothness on the entire half-space for the density defined by the Jacobian formula.

The guarded root and axiom checks passed for 309 modules and 559 theorems. The shape of the support, gradient image and probability transport for this example remain to be proved.

## Prove strict convexity and boundedness of the missing radius domain

For n < m, the function ‖y‖^(2m) / b^n lies strictly above its tangent at every different point in the positive half-space and at the origin. The scalar inequality follows from three applications of log x ≤ x − 1. Applied to H, this gives the supporting planes and gradient injectivity. Applied to the two terms of the squared gradient norm, it puts every open chord of the closure inside the domain, including chords from zero.

The guarded root build and axiom audit passed for 316 modules and 576 theorems. The image and the probability transport still require verification.

## Realize a missing radius and a one-dimensional median normal cone in every dimension at least four

The theorem `ray_realization` proves Proposition pr:ray for d = a + 3 and a > 0. It gives the normalized probability, gradient pushforward, smooth positive bounded density on a bounded strictly convex domain, zero median, one-dimensional normal cone and exact image of the gradient of the dual. RayFrontier proves that zero lies on the boundary.

RayHeight and RayDirection solve a scalar quadratic for the positive vertical coordinate. RayScale rescales the resulting vector to an exact preimage off the negative vertical ray. The positive pairing of y and its gradient excludes the entire ray. The ray is contained in a proper line, which suffices for the change of variables.

The guarded root compilation and axiom audit passed for 323 modules and 587 theorems. The higher-dimensional cone constructions and Liouville rigidity remain open.

## Prove the section polar formula and transport reduction for higher-dimensional normal cones

With a unit vector e orthogonal to a subspace V, the angle is the projection onto V divided by vertical height. SectionNormals proves the exact polar formula from (cone-normal), its dimension dim V + 1 and boundary membership of zero for homogeneous rank sublevels.

HomogeneousRankImage proves coverage by a separate argument. The complement of the normal cone inside the ball is star-convex about e/2. The image is open by the inverse function theorem. For relative closedness, compactness produces a limiting preimage. Monotonicity and homogeneity force every limit of ranks with preimages tending to zero into the normal cone.

SectionTransport applies this to give the probability, transport law, median and exact range. It assumes strict support, differentiability, homogeneity, a bounded convex sublevel whose closure stays in the cone except at zero, and density estimates. Proving these for the angular potential, smoothness of the density and strict convexity of the closure is still required for th:cone-shape. Guarded root compilation and axiom audit passed for 335 modules and 606 theorems.

## Differentiate the angular integral and prove the cone gradient and sublevel estimates

WeightedDerivative and WeightedSmooth prove differentiation under the radial integral and preservation of smoothness by induction. AngularEuler derives the radial identity by a change of variables and the fundamental theorem of calculus. ConeCalculus proves the gradient and squared norm formulas in (De) for the integral potential with a smooth kernel on an open convex section containing zero.

For positive τ and α, a nonnegative kernel with closed finite sublevels gives a bounded rank sublevel whose closure lies in the cone together with the origin. The gradient scales with degree d when 2l = d + α + 1. The kernel construction, edge and Hessian estimates, strict convexity and density verification are still needed. Guarded root compilation and axiom audit passed for 351 modules and 632 theorems.

## Derive strict cone geometry and smooth density from the angular estimates

The squared gradient norm is a positive sum of two quotients. For a positive concave height B, the scalar tangent inequality proves strict convexity of (‖y‖²)^m / B(y)^n when m > n. Lifting the two inverse powers from the section gives strict convexity of both the potential and the squared gradient norm. Homogeneity handles chords from the origin. JacobianSmooth proves smoothness of the density wherever the gradient and determinant are nonzero.

The theorem cone_realization_of_estimates combines these arguments with the image, median and transport results. It still requires a smooth nonnegative kernel with closed finite sublevels, both inverse-power concavity inequalities and two-sided density bounds. These are open obligations of the paper. Guarded root compilation and axiom audit passed for 365 modules and 659 theorems.

## Derive both cone power concavity claims from directional estimates

PowerLines proves the line criterion for negative powers. PowerFactor applies it to the weighted angular integral. PowerSize uses the squared norm and Euler identity, with separate compact and collar estimates for the derivatives of k and the squared gradient norm. The kernel, directional estimates and uniform density bounds are still required. No additional literature assumptions were introduced. Root import passed for 375 modules and the axiom audit covered 674 theorems.

## Prove simultaneous small parameter concavity from compact and collar data

CompactJet derives all compact-region bounds from smoothness and a uniform lower Hessian bound for k. ConePowers combines them with the collar inequalities and the directional angular integral bound for all sufficiently small positive τ. These latter estimates, the coercive kernel and density estimates remain to be established. The root import passed for 377 modules and the audit verified 678 theorem dependencies.

## Bound the angular integral and its directional gradient by radial integration

RadialJet differentiates the weighted integral twice along lines. AngularMajorant bounds it uniformly using the homogeneous gauge and the integrable edge exponent. AngularGradientBound integrates a quadratic inequality to control the squared directional derivative by the directional Hessian. ConeCollar uses these results to discharge the angular gradient hypothesis of ConePowers. The compact kernel and collar hypotheses remain explicit. The two-sided Hessian asymptotics and density estimates are separate outstanding steps. Root import passed for 384 modules and the axiom audit covered 687 theorems.

## Derive cone collar inequalities from the quantitative gradient expansion

KernelCollar proves the kernel inequality from the power formula and nonnegative gauge Hessian. EdgeExpansion bounds both derivative errors of the smooth amplitude on the graph of the defining function raised to β. ConeExpansion applies this to the squared gradient norm and derives both concavity claims for sufficiently small positive τ. The positive expansion, uniform derivative bounds, collar size and kernel hypotheses remain explicit. Deriving them and proving the density estimates remain open. The guarded root import passed for 396 modules and the axiom audit covered 702 theorems.

## Select a uniform collar from the smooth scaled gradient extension

ConeExtension constructs the amplitude from the scaled gradient and uses compactness to obtain its positive minimum and two derivative bounds. ChooseEdgeCollar selects a single compact complement for the two smallness conditions. The actual smooth nonzero extension and gauge and kernel data are still hypotheses. The root import passed for 401 modules and the audit verified 709 theorem dependencies.

## Resolve the radial edge integral by a smooth tail primitive

EdgeTail proves smoothness across zero after substituting the l-th root of the defining function. EdgeTailDerivative and RadialTail identify its derivative along a ray. AngularTail proves the exact angular integral decomposition wherever the kernel has the prescribed edge formula along the outer segment. RegularPart proves smoothness of the regular term at a fixed contraction. The gradient extension and the kernel and density estimates remain to be proved. Root import passed for 406 modules and the audit verified 716 theorem dependencies.

## Construct the scaled gradient extension and prove both cone power inequalities

AngularExtension differentiates the fixed-cut integral decomposition, constructs a smooth extension of the scaled gradient and proves its boundary value is half the gauge gradient. Homogeneity gives nonvanishing on the boundary and continuity yields a collar. KernelPowers derives both inverse-power concavity inequalities for every sufficiently small positive parameter. It requires a continuous homogeneous squared gauge, smooth off its zero set with a uniform Hessian lower bound, and a smooth coercive kernel with the prescribed edge formula. Constructing these data and proving the Hessian and density estimates remain open. The guarded root import passed for 411 modules and the axiom audit covered 724 theorems.

## Construct the smooth cone kernel and reduce realization to density estimates

SmoothPlus integrates a smooth monotone transition. Adding it to the quadratic base yields the exact edge power when the gap exceeds one and differs from the base by a constant near the origin. KernelHessian proves the uniform lower bound min(2, β c) from the gauge Hessian bound c. ConeKernelData obtains closed finite sublevels and both concavity conclusions. ConeDensityReduction gives the realization for sufficiently small positive parameters under the stated gauge and density hypotheses. Deriving the gauge from the input geometry and proving the density bounds remain open. The root import passed for 420 modules and the audit covered 743 theorems.

## Derive the squared gauge bounds from section geometry including intervals

PositiveBoundaryCurvature uses smooth local defining functions with nonzero outward differential and positive tangent Hessian. Convexity yields radial transversality. In dimension one the proof uses the isolated frontier points directly. ScalarImplicit gives smoothness away from zero. Differentiating the normalized boundary curve twice and using homogeneity gives positive Hessian and uniform two-sided bounds on the squared gauge. CurvedRealization now uses the section geometry directly. Its inverse density bound still needs proof. Root import passed for 434 modules and the axiom audit covered 763 theorems.

## Prove both angular estimates for curved sections and intervals

AngularHessianBounds proves the two-sided anisotropic Hessian comparison on all of W for every positive exponent. EdgeMass integrates the derivative of an explicit radial primitive. AngularGradientValue proves the gradient-square comparison and a uniform bound on the potential for exponents in (0,1). Both results use the section geometry directly, with no additional literature inputs. The determinant and inverse density estimates are still needed for the cone theorem. Root and axiom checks passed for 446 modules and 785 theorems.

## Control the scaled angular size up to the edge

For positive τ, AngularSizeBounds proves that δ^(2β) G² has positive lower and finite upper bounds throughout W using the scaled gradient extension and the collar formula for k. The constants may depend on τ. This proves the angular growth estimate after eq:angular-bounds, leaving the determinant and inverse density comparison open. Root and axiom checks passed for 448 modules and 787 theorems.

## Reduce curved realization to the Jacobian determinant comparison

ConeRankBounds derives positive two-sided bounds for the full gradient norm divided by L δ^(-β) throughout the cone. ConeDetAlgebra proves the exact power identity for the model determinant. ScaleDensity transfers the norm and determinant estimates to inverse density bounds. ConeDetReduction applies this to the transport theorem for small positive τ. The Jacobian determinant comparison remains an explicit unproved premise, not a literature input. Root and axiom checks passed for 453 modules and 793 theorems.

## Compute the angular model determinant and control its normal coefficient

AngularModel realizes the angular comparison form by a rank-one correction. Its determinant is exactly (δ + ‖∇q‖²)/(δ (δ^β)^n). NormalCoefficient bounds the numerator above and away from zero using homogeneity and boundedness. AngularModelBounds combines this with the Hessian comparison on intervals and curved sections. The full cone Jacobian still requires a determinant comparison and the radial and mixed terms. Root and axiom checks passed for 456 modules and 797 theorems.

## Transfer quadratic form bounds to the angular Hessian determinant

DetCompareForms proves a two-sided determinant comparison for symmetric maps by decomposing positive differences into rank-one increments. GradientHessian identifies the derivative of the gradient with the symmetric Hessian. AngularHessianDet proves that the absolute determinant of the actual angular Hessian is comparable to 1/(δ (δ^β)^n) throughout the section. The full cone still needs the radial and mixed estimates and the change of coordinates. Root and axiom checks passed for 462 modules and 805 theorems.

## Prove the full cone Hessian estimate including the mixed term

ConePotentialSecond computes the second derivative including the acceleration of the section angle. RadialEstimates bounds the radial Hessian ratio below by J/l and controls the logarithmic derivative of the weight. MixedEnergyBounds absorbs the cross term for 4 τ N R ≤ 1/l. ConeHessianEnergy proves the two-sided comparison with H times the sum of J and the angular Hessian for all sufficiently small positive τ, with constants uniform in the cone point and direction. The change of coordinates and full Jacobian comparison remain open. Root and axiom checks passed for 472 modules and 818 theorems.

## Compute the full comparison determinant in sheared cone coordinates

ConeShear removes the angular drift with determinant one. OrthogonalBlocks and AxialBlock split the transformed form into angular and complementary components. ConeModelDet identifies its scaled determinant as (δ+‖∇q‖²)(1+b²/A) S^(l+n). BlockEnergy controls the error from the projected component using boundedness of the section. Transfer to the actual Jacobian remains open. Root and axiom checks passed for 481 modules and 834 theorems.

## Prove the prescribed normal cone theorem for all admissible sections

[cone_shape](P21481/PrescribedCone.lean) proves th:cone-shape with j = dim V + 1, 2 ≤ j and 2j < d-1. The axis is a unit vector perpendicular to V. W is a bounded open convex neighborhood of zero in V, with either dim V = 1 or positive boundary curvature in the local defining-function formulation of SectionGeometry. The construction gives a probability with smooth density bounded above and away from zero, strictly convex bounded support, median zero on its boundary and the prescribed normal cone. ConeJacobianBounds proves the remaining determinant comparison for all sufficiently small positive τ. No literature hypothesis or unproved analytic estimate is needed for this theorem. The root and axiom checks passed for 486 modules and 839 theorems. The [audit](verification/prescribed-cone-axioms.txt) lists only propext, Classical.choice and Quot.sound for cone_shape.

## Prove all admissible normal dimensions and assemble the range theorem

[realize_normal_dimension](P21481/RealizeNormalDimension.lean) constructs examples for every natural j with 2j < d-1 in the given space, using the ball, ray and prescribed-cone theorems. ConeFrame selects the perpendicular axis and subspace. BallCurvature verifies the curved section assumption for their unit ball. [distribution_range](P21481/DistributionRange.lean) combines existence, the sharp strict inequality, median membership in the closure, both continuity statements, the exact fiber and the two homeomorphism cases. The forward direction uses the supplied McCann transport and Rockafellar sum rule specified in Claims.md. The existence theorem needs neither input. The contour corollary and global classification remain open. Root and axiom checks passed for 490 modules and 843 theorems.

## Identify all contour frontiers and their exact boundary intersections

[quantile_contour_properties](P21481/ContourProperties.lean) identifies the original slope region with the closed rank ball image and proves that its ambient frontier is the corresponding quantile contour for every radius in (0,1). When the median is interior it proves the closed ball homeomorphism and the concentric sphere formula. When the median lies on the support boundary, every contour contains it and distinct contours intersect only there. This uses the phase 1 inputs of distribution_range. The simultaneous tangent sphere coordinates and the boundary case of the closed ball assertion are still open. Root and axiom checks passed for 496 modules and 850 theorems.

## Collapse the normal directions by a continuous sphere surjection

SphereCollapse constructs the sphere map for the boundary case of cor:contours. For a positive functional p on the nonzero normals and a unit normal n, normalize dist(x,N) x + max(0,⟨p,x⟩)^2 n. The resulting map hits every direction and is injective outside N, with fiber N intersected with the sphere over n. The radial extension and continuity of the inverse at the median remain open. The audit now reads qualified theorem names. The preceding 850 entries were checked against the old report and all 18 CollapseAxis methods were identified separately. Root and axiom checks passed for 503 modules and 875 theorems.

## Prove the boundary closed ball conclusion and simultaneous contour images

Given RangeTopology, a boundary median and a CollapseAxis, contourMap_bijOn gives one bijection sending the median to zero. With e = -n, contourMap_images maps each closed quantile region to the closed ball centered at a • e of radius a and each contour to its sphere. Compact descent gives the closed ball homeomorphism at each level. Global continuity in both directions still requires a separate argument. Guarded root check and axiom audit passed for 510 modules and 894 theorems.

## Prove the global homeomorphism for all boundary contours

Theorem boundary_contours completes cor:contours together with quantile_contour_properties. It constructs one homeomorphism on the support with the median adjoined and proves both image formulas for every radius in (0,1). The forward limit uses closedness of the dual slope graph and contact rigidity. For the inverse, quantile_normal_bound tests the slope inequalities in the output direction and works even at unit normal ranks. The transport hypotheses and the cited Rockafellar decomposition ContactSum suffice. Guarded root check and axiom audit passed for 518 modules and 902 theorems. The support flatness proposition is still open.

## Geometry of support flatness

[flat_projection_bound](P21481/FlatProjection.lean) tests the normal inequality in the direction of the projected displacement. A normal disk of radius $a$ and a rank within $s$ of its center give $a\lVert P_E(y-m)\rVert\le s\lVert y-m\rVert$. [flat_segment](P21481/FlatSegment.lean) preserves this bound when the output is contracted to any smaller positive radius, including when the median is on the boundary. Both modules passed individual Lean checks. The preceding root audit covers the development through boundary contours.

## Sharp support flatness

The [normal disk](P21481/FlatNormalDisk.lean) gives a rank tube of width $s$ with [volume bounded below](P21481/FlatTubeVolume.lean) by a constant times $s^{d-j}$. If all slopes stay within distance $r$ of the median, their [volume](P21481/FlatOutputVolume.lean) is at most a constant times $s^j r^d$. The [choice of width](P21481/FlatBalance.lean) makes these incompatible by the [mass comparison](P21481/FlatSlopeMass.lean). The resulting [escape](P21481/FlatEscape.lean) and contraction give [the asserted order](P21481/SupportFlatness.lean) for every sufficiently small radius.

[Ray](P21481/FlatSharp.lean) and [higher-dimensional cone](P21481/ConeFlatLower.lean) examples yield a matching lower bound for every admissible positive dimension. [No larger exponent works](P21481/FlatStrict.lean). A [quadratically separated supporting plane](P21481/QuadraticSeparation.lean) at every boundary point forces an interior median. The transport argument uses the same given potential and ContactSum as the range theorem. The examples construct their own transports.

## One subsequence for all positive heights

[Affine section convergence](P21481/AffineSectionSubsequence.lean) proves the geometric convergence part of the rescaling lemma. Assume nonnegative potentials and linear coordinates in which the height-one section contains a translate of the unit ball and lies inside a fixed ball of radius $R$. For arbitrary positive reference heights, a single subsequence of the normalized sections converges in Hausdorff distance locally uniformly on $(0,\infty)$.

The [height comparison](P21481/SectionHeight.lean) contracts a point at height $w$ by $v/w$ for $0<v\le w$. This gives [equicontinuity](P21481/HeightBody.lean), so [Arzelà–Ascoli](P21481/HeightAscoli.lean) applies in the metric space of nonempty compact sets. At every height $v$, the [limit](P21481/HeightViewLimit.lean) is convex, contains a closed ball of radius $\min(v,1)$ and lies in the centered ball of radius $R\max(1,v)$. The limiting projected mass still needs a separate argument.

### Step 6 · One subsequence for all positive heights

For entire convex potentials with minimum zero at the origin and two-sided radial mass bounds, [EntireSectionJohn](P21481/EntireSectionJohn.lean) gives a normalized dual section containing a translated unit ball and contained in the ball of radius twice the dimension. The lower mass bound rules out empty interior.

[ViewMassVolume](P21481/ViewMassVolume.lean) bounds the normalized mass above and away from zero and proves the volume bound with exponent $d/(d+1)$. [EntireViewSubsequence](P21481/EntireViewSubsequence.lean) chooses paired coordinates and one subsequence for the operator, mass coefficient and sections at all positive heights. The section convergence is locally uniform in Hausdorff distance. The operator is the scaled adjoint in ambient coordinates. Identifying the projected measure in principal coordinates remains open.

### Step 6 · Passing to projected measures

[ProjectedMass](P21481/ProjectedMass.lean) gives the exact change of variables for the Monge–Ampère measure and for the singular radial reference measure. The latter acquires the scalar $s$ under the inverse coordinate map. Dividing by the slope volume factor gives [two-sided bounds](P21481/ProjectedSandwich.lean). The [squeeze argument](P21481/ProjectedTestSqueeze.lean) transfers nonnegative test limits as the relative error vanishes.

For $D_i$ converging to $Q$, suppose $|Qx|\le C|D_i x|$ eventually for all $x$ and the limiting cylinder over the test support has finite source mass. Then [bounded continuous tests](P21481/ProjectedIntegralLimit.lean) converge under pushforward. [Positive-radius shells](P21481/ProjectedShell.lean) have null preimage even for singular $Q$, so [the same method](P21481/ProjectedLIntegral.lean) gives [convergence of the angular moments](P21481/ProjectedMomentLimit.lean) using the unit ball indicator. The cylinder condition still needs justification in higher rank. Rank one needs the separate concentration argument.

### Step 6 · Why rank two is the threshold

[Finite cylinder mass](P21481/ProjectedCylinder.lean) holds for every linear map of rank at least two. Write $k$ for the dimension of its kernel. On the shell $R\le |x|\le 2R$, the inverse image of a fixed ball has [volume](P21481/CylinderGrowth.lean) at most a constant times $R^k$, since its [transverse coordinates](P21481/CylinderTransverse.lean) are bounded. The [radial density](P21481/RadialShellUpper.lean) contributes $R^{1-d}$. The product is at most a constant times $1/R$ for $R\ge1$, so [dyadic summation](P21481/DyadicMass.lean) applies.

[Principal domination](P21481/PrincipalDomination.lean) proves $|Qx|\le2|D_i x|$ eventually, uniformly in $x$, when the input principal frame is fixed. The output frames may vary. The coordinate choice matters when the limit has a kernel.

### Step 6 · The projected limit in principal coordinates

Suppose the input principal frame is fixed, the limiting map $Q$ has rank at least two, and the normalized masses tend to $m>0$. Write $P$ for the image of the original radial law under $Q$. [HigherRankScale](P21481/HigherRankScale.lean) proves that the scalar multiplying the projected law tends to $m/P(B_1)$. [PrincipalProjectedLimit](P21481/PrincipalProjectedLimit.lean) then gives convergence to that multiple of $P$ against bounded continuous nonnegative tests vanishing outside a ball, including the vanishing relative error in the original mass law. [ProjectedOpenMass](P21481/ProjectedOpenMass.lean) shows that an open set has positive limiting mass exactly when it meets the range of $Q$.

The moving principal frames in the section extraction still need to be aligned. Identifying the intrinsic radial law on the image and treating rank one also remain open.

### Step 6 · Removing the fixed input frame hypothesis

[HigherRankProjectedLimit](P21481/HigherRankProjectedLimit.lean) proves the same projected limit for arbitrary convergent invertible operators whose limit has rank at least two. It allows bounded nonnegative measurable tests vanishing outside a ball and continuous almost everywhere for the limiting image measure.

Why does a moving kernel cause no loss? From any subsequence, extract a further one on which the input frame rotations $R_i$ converge to an isometry $U$. Precompose the operators with $R_i U^{-1}$. This [aligns their input axes](P21481/AlignPrincipalInputs.lean) while preserving the limiting operator. [Rotation invariance](P21481/RotateInput.lean) preserves the projected radial law and the angular moment at each index. The subsequence criterion gives convergence of both the [tests](P21481/HigherRankTestLimit.lean) and the [normalizing factors](P21481/MovingFrameScale.lean) along the original sequence. The original mass measures need only satisfy the two-sided comparison.

### Step 6 · Concentration on a limiting line

Suppose the invertible operators $D_i$ converge to a rank one map $Q$ in dimension at least two. Let $P_i$ be the image of the original radial law under $D_i$. [RankOneConcentration](P21481/RankOneConcentration.lean) proves that for every fixed positive distance from the line $\operatorname{im} Q$, the fraction of the mass of the open unit ball lying farther away than that distance tends to zero.

Choose $v$ with $|Qv|=1$. The [moving unit vectors](P21481/MovingPoleLimit.lean) in the directions of $D_i v$ have bounded inverse images. In contrast, a point with a substantial transverse coordinate must have a [large inverse image](P21481/MovingPoleTailBound.lean). This permits [packing arbitrarily many disjoint bands](P21481/MovingPolePacking.lean) in the unit ball. Each band retains a fixed fraction of the transverse mass. The [change to the limiting line](P21481/PoleLineDistance.lean) costs at most twice the distance between the two unit vectors.

[ProjectedEven](P21481/ProjectedEven.lean) proves exact central symmetry of each reference image. Passing from concentration and symmetry to the normalized two-pole test limit remains open.

### Step 6 · Equal weights in rank one

[RankOneProjectedLimit](P21481/RankOneProjectedLimit.lean) treats a sequence of invertible operators converging to rank one in ambient dimension at least two. Assume the paired coordinate identity, a vanishing relative error in the two-sided mass comparison, and convergence of the normalized masses to $m>0$. For a unit vector $e$ spanning the limiting image, the limit acts on every continuous, compactly supported, nonnegative test $f$ by

$$
\frac{m}{2}\int_0^\infty \bigl(f(re)+f(-re)\bigr)\,dr.
$$

The [unit ball normalization](P21481/UnitProjection.lean) makes the radial coordinate have [ordinary length measure](P21481/UnitRadialTest.lean). For even tests, [uniform continuity](P21481/EvenPoleUniform.lean) controls the error near the limiting line and [concentration](P21481/UnitPoleConcentration.lean) controls its complement. [Central symmetry](P21481/UnitEvenIdentity.lean) then gives equal weights. [Dilation](P21481/TwoPoleTestLimit.lean) handles arbitrary support radii and [the two-sided comparison](P21481/UnitLimitTransfer.lean) restores the original mass law.

### Step 6 · Simultaneous limits

[JointViewLimit](P21481/JointViewLimit.lean) starts with arbitrary positive heights, entire convex potentials normalized at zero, and measures agreeing on measurable sets with the volumes of the corresponding slope images. The two-sided radial error tends to zero. It constructs paired coordinates, proves uniform mass and volume bounds and the formula for the rescaled slope measure, and extracts one subsequence for the operators, mass coefficients, all positive-height sections and rescaled measures.

[ProjectedViewLaw](P21481/ProjectedViewLaw.lean) states both rank cases in the ambient space. The rank one branch gives the sum of two ray measures with equal coefficients. In higher rank the reference measure is pushed forward from the ambient space. Its intrinsic description on the limiting subspace is still to be formalized.

### Step 6 · The radial law on the image space

[IntrinsicViewLaw](P21481/IntrinsicViewLaw.lean) identifies the higher rank limit as a finite positive multiple of a linear image of the radial law on $W=\operatorname{im}Q$. In the self-adjoint case, including the principal coordinates of the paper, the linear map is the restriction of $Q$ to $W$. For a general operator, [IntrinsicRadialMap](P21481/IntrinsicRadialMap.lean) first identifies $W$ isometrically with the orthogonal complement of the kernel.

The proof uses [orthogonal product integration](P21481/OrthogonalHaarIntegral.lean). At a nonzero projected point of length $r$, scaling the fiber variables by $r$ contributes $r^{d-k}$ to the volume element. The density contributes $r^{1-d}$. Their [product](P21481/OrthogonalFiberIntegral.lean) gives $r^{1-k}$, the correct density for the $k$-dimensional image. The [cylinder estimate](P21481/OrthogonalCylinderMass.lean) shows that the [proportionality factor](P21481/OrthogonalRadialMap.lean) is finite and positive for $k\ge 2$.

### Affine views and the limiting sphere

[Affine views](P21481/Views.lean) uses a single subsequence for the operators, sections, mass factors and measures. [Aligning the two principal frames](P21481/SymmetricNormalization.lean) preserves both ball inclusions and makes the normalizing map self-adjoint. [This property passes to the limit](P21481/SymmetricViewLimit.lean), so the [intrinsic map](P21481/PrincipalViewLaw.lean) is the restriction of the limiting operator to its image.

In rank one, [two equal atoms](P21481/TwoPoleAngularLaw.lean) determine the angular measure. In higher rank, write $T$ for the restriction. [The construction](P21481/IntrinsicAngularLaw.lean) sends each unit vector $u$ to $Tu/\|Tu\|$ with weight $1/\|Tu\|$, up to a positive constant. [AngularRepresentation](P21481/AngularRepresentation.lean) tests support on every open set and gives polar integration for all nonnegative measurable functions. Convergence itself is tested on nonnegative continuous functions with compact support.

### Locating slopes by comparing heights

For a fixed rank $x$, [heightGain](P21481/HeightGain.lean) is the support function of the dual section at $x$ minus the height. It is [concave in height](P21481/HeightGainConcave.lean) and [continuous in rank](P21481/HeightGainContinuous.lean). Each slope at $x$ gives a [maximizing height](P21481/HeightGainMax.lean).

Compare heights $v<w$. If the gain increases, all slopes lie outside the section at $v$. If it decreases, all slopes lie inside the section at $w$. [Both comparisons hold on open sets](P21481/OpenHeightCutoff.lean), even when the maximizing height is not unique. This proves the finite comparison in the cutoff argument. Passing to the limiting rank measure is still open.

### Passing strict comparisons to the limit

At a fixed rank $x$, changing a compact section by Hausdorff distance $δ$ changes its support by at most $δ\|x\|$. Together with continuity in rank, this gives a [single open neighborhood](P21481/BodyGainStrict.lean) on which the strict comparison holds for every sufficiently large index.

The [radial test](P21481/RadialSecantCutoff.lean) uses only the right derivative of the limiting support at height $v$. If $rH'_+(v)>1$, the slope image misses the section at $v$. If $rH'_+(v)<1$, the slope image lies in the section at $w$ for every sufficiently close $w>v$. In this case the neighborhood and starting index can depend on $w$. The measure argument must still pass down to $v$.

### The right derivative and the cutoff radius

For each direction, the support of the limiting section is [nondecreasing](P21481/LimitSupportMono.lean) and [concave](P21481/LimitSupportConcave.lean) in positive height. Its right derivative exists at every positive height. [The radius comparison](P21481/LimitRadiusCutoff.lean) uses the reciprocal of this derivative in the extended nonnegative reals, so a zero derivative gives infinite radius. The two strict comparisons leave at most one undecided positive radius per ray. The limiting measure identity and the second moment bound remain open.

### Comparing the rank measures

[The integral reduction](P21481/CutoffFromRegions.lean) treats nonnegative Borel tests. The upper estimate excludes the open region where every slope eventually misses the section. For the lower estimate, take heights decreasing to the target. Every rank strictly below its cutoff belongs to the full slope region at all sufficiently late heights. [The measure comparison](P21481/EventualRegion.lean) only requires convergence on measurable sets. [The radial calculation](P21481/CutMass.lean) includes infinite radii. This reduction still requires verification of the bounds and continuity for the actual measures.

### Right continuity and the second moment

The [nested limiting sections](P21481/NestedLimitSections.lean) satisfy $B(v)=\bigcap_{w>v}B(w)$ at heights of right continuity in Hausdorff distance. For a fixed measurable map $G$, the [pushforward of volume restricted to these sections](P21481/SectionPushRight.lean) therefore converges on every measurable set as $w$ decreases to $v$.

Under the two regional measure inequalities in [the section formula](P21481/CutoffSectionPush.lean), testing by the norm gives the [exact identity](P21481/CutoffSecondMoment.lean)

$$\int R(v,\theta)^2\,d\alpha(\theta)=2\int_{B(v)}\|G(y)\|\,dy.$$

This identity allows infinite values. The application still needs the regional bounds for the inverse gradient and an upper bound on its integral.

### Passing regional comparisons through compact tests

[Local agreement](P21481/CompactEventualAgreement.lean) holds uniformly on each compact subset after a sufficiently large index. [Continuous tests](P21481/RestrictLocalTests.lean) transfer the comparison to the limiting measures by regularity. The [regional bounds](P21481/SlopeRegionBounds.lean) follow for the measures of slope images and their intersections with a section.

[The combined reduction](P21481/CutoffTestLimits.lean) now asks for convergence against compactly supported continuous tests on these two sequences. The first limit is in the affine views lemma. Identifying the second limit with the inverse gradient and bounding its first moment remain necessary.

### Realizing each truncated measure by an inverse gradient

[Interior points of the section](P21481/SectionInteriorRank.lean) admit maximizing ranks because the pairing decays outside a sufficiently large ball. At a differentiability point of the [conjugate](P21481/EntireDual.lean) the maximizing rank is unique. [Almost everywhere differentiability](P21481/AeDiffConvexInterior.lean) and the null boundary then give the [mass formula](P21481/SectionInverseMass.lean) for every Borel set, without assuming its slope image is Borel. [The cutoff reduction](P21481/CutoffInverseLimits.lean) uses these concrete pushforwards.

### Integrals over moving sections

[Separation of convex sets](P21481/InnerBallTransfer.lean) controls membership under Hausdorff convergence. Every interior point keeps a fixed ball inside the approximating bodies, and exterior points eventually stay outside. The boundary of the limit is null. With almost everywhere convergence of the maps on the interior, [dominated convergence](P21481/MovingSectionTestLimit.lean) applies to compact tests and [Fatou](P21481/MovingSectionMoment.lean) to their norms. [The reduction](P21481/CutoffAeGradient.lean) still asks for almost everywhere convergence of the conjugate gradients and a first moment estimate on each approximating section.

### Identifying the limiting gradient

[The limiting height](P21481/LimitHeight.lean) is the infimum of the positive heights whose sections contain the point. On the union of their interiors, [bounded maximizing ranks](P21481/EventualSectionRanks.lean) give the upper estimate for [pointwise convergence](P21481/LimitHeightTendsto.lean). The lower estimate uses exclusion from smaller sections. The limit is convex. At a differentiability point every cluster point of the maximizing ranks is the same gradient. This gives [almost everywhere convergence](P21481/LimitHeightGradientAE.lean) for each positive height.

[The cutoff integral](P21481/CutoffIntegral.lean) now holds for all nonnegative Borel tests under the section and measure convergence hypotheses of affine views. It includes the mass formula and the exact second moment identity. The latter still allows infinity.

### The finite second moment in the cutoff lemma

[The cutoff lemma](P21481/CutoffLemma.lean) combines the test identity with a finite bound. Here is a discrete proof of the estimate. Extend the depth $v-\Psi_i$ by zero outside the section interior. Its superlevel sets are convex, so the values at equally spaced points on any chord first increase and then decrease. [The sum of the drops](P21481/DepthDropSum.lean) is at most $v$. For $n$ steps of length $1/n$, the starting point must lie in the ball enlarged by one for any drop to occur.

Translation invariance gives a uniform integral bound on the positive difference quotients. [Fatou's lemma](P21481/DirectionalIntegral.lean) passes this bound to each positive directional derivative. Summing over both signs of an orthonormal basis bounds the gradient integral by twice the dimension times $v$ times the enlarged ball volume. The radius before enlargement is $2d\max(1,v)$ for normalized views. The cutoff second moment is twice the gradient integral in the limit.

### The polar term in the height limit

For a positive height $v$, write $H$ for the support function of the section. [All slopes](P21481/StrictPolarSlopes.lean) at ranks with $H(x)<v$ belong to the section. The [inverse mass formula](P21481/SectionInverseMass.lean) and Markov's inequality therefore bound the [mass beyond radius $N$](P21481/StrictPolarTail.lean) by the gradient bound divided by $N$.

For the limiting angular law, each ray meets $H(x)=v$ at most once. Thus [the level has zero mass](P21481/PolarLevelNull.lean). The [mass of the strict polar](P21481/StrictPolarMass.lean) is the integral of $v/H(\theta)$, with infinite ray length when $H(\theta)\le 0$. These estimates leave the convergence of the moving polar masses to be proved.

### The limit in normalized coordinates

Fix a positive height $v$. On each compact subset of the strict polar, the approximating support functions are [eventually below the threshold](P21481/CompactGainEventually.lean). The [lower bound](P21481/MovingOpenLower.lean) follows by inner approximation. For the [upper bound](P21481/MovingClosedUpper.lean), first choose a ball large enough to control the mass outside it. Inside the ball a compactly supported test majorizes the moving set for all sufficiently large indices. Nullity of the limiting level makes the two bounds agree.

The [polar mass limit](P21481/SectionPolarLimit.lean) is the angular integral of $v/H$, bounded by the section volume. [Integrated volumes](P21481/IntegratedVolumeLimit.lean) converge by dominated convergence, first in space and then in height. [The real functional](P21481/NormalizedFunctionalLimit.lean) combines these limits after proving finiteness of both terms. The parameters are left arbitrary in this convergence step. The change from original to normalized coordinates and the derivative formula still require proofs.

### Returning to the original heights

For paired linear maps satisfying $\langle Ly,Tx\rangle=t\langle y,x\rangle$, write $V=|\det L|$. The [integrated section volume](P21481/IntegratedVolumeScale.lean) picks up a factor $tV$, while the [strict polar mass](P21481/StrictPolarScale.lean) picks up $V$. Dividing the first integral by the height cancels $t$. The [scaling identity](P21481/SectionFunctionalScale.lean) therefore has factor $V/t^\gamma$.

[Convergence at every positive height](P21481/OriginalFunctionalLimit.lean) follows along the chosen affine views. The theorem takes the section and measure convergence data as inputs. It does not address the derivative or the equality case.

### Explicit volume comparison

On the upper half of the height interval, each section contains a half-scale copy of the final section. This gives a [lower bound](P21481/IntegratedVolumeLower.lean) of $2^{-(d+1)}$ times the final volume for the mean volume. Nesting gives the upper bound, and the polar mass is at most the final volume. Thus the coefficients of $v^{-\gamma}M(v)$ in the [two-sided estimate](P21481/LimitFunctionalBounds.lean) are $(1+\gamma)2^{-(d+1)}$ and $(1+\gamma)(1+\beta^{-2})$.

### Local absolute continuity before differentiation

Write $P(v)$ for the angular integral of $v/H(v,\theta)$. The [strict polars are nested](P21481/StrictPolarNested.lean) before passage to the limit, so [their limiting mass is nondecreasing](P21481/PolarMassMonoFinite.lean). The support functions are nondecreasing as well, which gives $sP(t)\le tP(s)$ for $0<s\le t$. Together these inequalities give a [Lipschitz constant](P21481/PolarMassAC.lean) of $P(b)/a$ on $[a,b]$ when $a>0$.

The [integrated volume](P21481/IntegratedMassAC.lean) has Lipschitz constant $M(b)$ there by nesting. Multiplication by the smooth height weights gives [absolute continuity of the limiting functional](P21481/LimitFunctionalAC.lean). This argument does not require differentiating under the angular integral.

### The sign of the angular term

The support function $H(v,\theta)$ divided by height is [nonincreasing](P21481/LimitSupportRatio.lean). Taking the right derivative and using the finite mass of the [measurable radius](P21481/SupportRadiusMeasurable.lean) gives [$R>0$ and $HR\ge v$](P21481/CutoffProductAE.lean) almost everywhere for each fixed $v>0$. Hence $z=\beta HR/v\ge\beta>0$.

The angular integrand factors as $R(z-1)^2(z+1)/z^2$. It is bounded above by $Rz+R/\beta^2$. The first term is integrable by the second moment estimate and [boundedness of the support function on the sphere](P21481/WeightedRadiusIntegrable.lean). Thus [the angular integral](P21481/HeightLossIntegral.lean) is finite, nonnegative and zero exactly when $z=1$ almost everywhere. This does not yet prove the derivative identity or the bound for the other term in the dissipation formula.

### Differentiating the limiting functional

At height $v>0$ the [right secants](P21481/PolarSecantBound.lean) of $t/H(t,\theta)$ are nonnegative and bounded by $1/H(v,\theta)$ almost everywhere. This bound is integrable by finiteness of the polar mass. [Dominated convergence](P21481/IntegralRightDerivative.lean) gives the [right derivative of the polar integral](P21481/PolarMassRight.lean). The [derivative of the volume primitive](P21481/CumulativeRight.lean) follows by squeezing its right secants between the two endpoint volumes.

The [angular expansion](P21481/HeightLossExpand.lean) and the identities $\gamma=1-\beta$ and $(1+2d)\beta=1+\gamma$ give the [right derivative](P21481/HeightDissipationRight.lean). Lean records the ordinary height derivative, so multiplying it by $v/(1+\gamma)$ gives the logarithmic version in the manuscript. Local absolute continuity identifies the [ordinary derivative almost everywhere](P21481/HeightDissipationAE.lean). The remaining sign question is whether $A(v)\le (1+2d)\int_0^v M(w)\,dw$.

### Reduction to the height moment inequality

The missing estimate is $A(v)\le (1+2d)\int_0^v M(w)\,dw$ for every positive height. The Lean predicate [HeightMomentBound](P21481/HeightAntitoneOfMoment.lean) records this open obligation from the paper. Under that condition the dissipation identity gives monotonicity by absolute continuity. On a constant interval the right derivative vanishes, so [the angular ratio is one](P21481/HeightRatioOfStationary.lean) almost everywhere at each height short of the right endpoint.

The exceptional directions may depend on height. Fix two heights first. Concavity [bounds the secant](P21481/HeightSecantBracket.lean) between the two right derivatives. After substitution of the ratio identity both bounds depend continuously on direction. Full angular support extends them to all unit directions in the limiting subspace. Squeezing the right derivative and [integrating the resulting power law](P21481/PowerRatioConstant.lean) gives equality of normalized support functions. [Separation in the subspace](P21481/ScaledProjectionSubset.lean) gives equality of the projections.

### Bounding the support gap by height partitions

Let $p=\nabla\Psi(y)$, and let $X(t)$ be the integral on $B(t)$ of the positive part of $h_{B(t)}(p)-y\cdot p$. On $B(s)$ with $0<s<t$, concavity and the cutoff integral bound the [increase of the support function](P21481/OldSectionIncrement.lean) by $(t-s)M(s)/2$ after integration. On the [new layer](P21481/SupportGapLayer.lean), a supporting plane gives a pointwise bound of $t-s$.

Summing over a uniform partition leaves a total layer error at most the mesh size times $M(v)$. Sending the mesh size to zero gives [the support gap estimate](P21481/GapMassBound.lean), $X(v)\le\frac12\int_0^v M(w)\,dw$. The radial inner product still requires a separate estimate.

### Monotonicity in the limit

Write $J(v)=∫_0^v |B(w)| dw$. The [cutoff integral](P21481/HeightMomentCut.lean) identifies half the angular moment with the integral of the support function evaluated at the gradient. The [support gap](P21481/GapMassBound.lean) contributes at most $J(v)/2$. For the radial part, extend the depth by zero outside the interior and compare it with its value at $(1+1/n)x$. The [change of variables](P21481/DilationIntegral.lean) and [Fatou estimate](P21481/RadialIntegral.lean) bound the integral of the positive part of the radial derivative by $d J(v)$. This proves the inequality in (height-A) directly. The intermediate equality in that display is not needed for this proof.

[HeightLimit](P21481/HeightLimit.lean) now derives monotonicity and rigidity without a separate moment hypothesis. See the [inventory](Claims.md) for convergence, comparison, absolute continuity and the derivative formula.

### The projected height

The angular law is supported on the limiting subspace. The [cutoff identity](P21481/CutMemAE.lean) therefore puts the gradient in that subspace almost everywhere on each section. Integer heights exhaust the open domain.

To compare two points on a fiber, translate a nearby differentiability point by their difference. The supporting inequality compares the two heights because the displacement is orthogonal to the gradient. Continuity passes this comparison to the original points. Reversing them gives [equality](P21481/LimitHeightFiber.lean).

For [the sublevel identity](P21481/ProjectedSublevel.lean), interior points give one inclusion by closure. For the converse, a missing projected point remains missing at some strictly larger height by right continuity. Compactness then gives an open neighborhood disjoint from the epigraph below that larger height.

### Slicing the sections

Choose coordinates adapted to the projection. Haar measure becomes a positive finite constant times the product of Haar measures on the two factors. The [weight](P21481/HeightWeight.lean) is that constant times the measure of the open fiber. It is positive on the projected domain. Each fiber fits inside some compact section because height is constant along it, so its measure is finite.

The [slicing identity](P21481/ProjectedWeight.lean) integrates the weight against the indicator of $G ≤ v$. The weight vanishes off the projected domain. The boundary of the original convex section has zero volume, so restricting to the open height domain preserves the volume.

### Concavity of the fiber weight

The fiber over a convex combination contains the corresponding combination of fibers. Applying Brunn–Minkowski in the orthogonal complement and multiplying by the normalization constant proves the power concavity of the slicing weight. When that complement has dimension zero, each nonempty fiber is the entire one-point space, so the same weight is constant.

### Growth of the sections

Compare the decreasing functional at height one with its value at a variable height. The two-sided comparison with normalized volume gives the two bounds in (two-volumes). For the radius estimate, start with a fixed interior ball and place disjoint balls of half its radius along the first half of the segment from its center to a point of the section. Convexity keeps the balls inside, so their total volume bounds the length of the segment in terms of section volume.

### Removing the cutoff

At height $v$ the section lies in a ball of radius $C v^γ$. In almost every unit direction, the product of support and cutoff radius is at least $v$. Thus a sufficiently large height makes the cutoff exceed any prescribed test radius almost everywhere. The two inequalities in [LargeCutIntegral](P21481/LargeCutIntegral.lean) compare the cut integral to the integral over this test ball and to the full integral.

For the upper bound on the pushforward, exhaust the height domain by integer sections. For the reverse inequality, exhaust the target by balls and discard the null boundary of each section used in the comparison. [LimitGradientLaw](P21481/LimitGradientLaw.lean) gives equality of the measures on the ambient space.

### The two fiber formulas

[FiberPush](P21481/FiberPush.lean) starts with the selected views and a positive scaling of the limiting linear map. It produces a convex function and one weight that works in both identities. Only the concavity conclusion takes the classical Brunn–Minkowski input. The [density formula](P21481/FiberDensityMap.lean) shows that projected volume has precisely this weight. It lets us pull almost-everywhere differentiability on the projected domain back to the original domain. The supporting inequalities then give the [adjoint transformation of the gradient](P21481/ProjectedGradientAt.lean).

In rank at least two the change of coordinates cancels the linear distortion in the intrinsic radial law. In rank one, the two half-lines combine to give half the pushforward of length on the whole real line. In either case the result is a positive finite multiple of the [radial reference measure](P21481/Radial.lean), whose density in dimension $k$ is proportional to the norm raised to $1-k$.

### The conjugate on the projected space

[ProjectedConjugate](P21481/ProjectedConjugate.lean) uses sublinear growth of the radii to bound the supremum defining the conjugate at every point. The closed epigraph contains the origin, even when the projected domain does not. This gives the minimum value zero. Separating a point from the closed epigraph identifies the slopes at zero with the intersection of all positive projected sections.

On the open projected domain the two subgradient relations are inverse to one another. Outside a null set the projected function has a unique slope. Its weighted pushforward therefore computes the weighted mass of the conjugate slope image intersected with the open domain. The proof works for every Borel test set.

### The unique slope at zero

Suppose a nonzero point belongs to every positive projected section. For each height, choose any lift in the original section. A translated copy of half the interior has a fixed fraction of the volume. At its points there is room to move in both directions by a quarter of the lift, so the corresponding component of the gradient is at most four times the height in absolute value.

For small gradients, the [projected slab estimate](P21481/ProjectedSlabBound.lean) gives an upper bound of order $v log(e/v)$, uniform in the choice of lift. [Large gradients](P21481/GradientTailLinear.lean) cost at most a constant times $v$. The [lower bound](P21481/TwoVolumeBounds.lean) has order $v^γ$ with $γ<1$, a contradiction.

The [combined theorem](P21481/ProjectedEquation.lean) uses the same weight and radial normalization in both measure identities. In Lean the surviving subspace is called W, the conjugate is F and the positive radial constant is d. The theorem allows any positive rescaling of the limiting map, including the diameter normalization. The preceding unnumbered convergence statement for the diameter normalization requires separate verification.

### Diameter normalization and dyadic plateaus

[PhysicalLimit](P21481/PhysicalLimit.lean) uses the nonempty interior of the unit section to prove that the ratio of diameter to longest axis tends to a strictly positive number. Continuity of linear images on compact sets gives local uniformity in height. This argument does not require strict positivity of the limit operator on its range.

[PlateauHomothety](P21481/PlateauHomothety.lean) starts from convergence with a common normalizer and the two conclusions of the height theorem. Each positive height lies between two integer powers of two, so monotonicity forces constancy. Its equality case proves homothety in the original metric. The shape of the unit section is still unknown.

### Recovering the projected height

[DyadicGauge](P21481/DyadicGauge.lean) uses the closed epigraph description and the conjugate at zero from the projected equation. On the open domain, supporting slopes identify the closed sublevels with ordinary sublevels. Positive dilates of the unit section cover this domain and stay inside its closure. Taking interiors recovers the domain. The proof uses the infimum of admissible dilations only there, with a separate argument for height zero.

### Transport in radial coordinates

[HomogeneousPair](P21481/HomogeneousPair.lean) gives the three pointwise identities in the ball lemma. Differentiating the supporting inequality along a ray gives the Euler identity. Passing the same inequality to the closed epigraph identifies the contact point. A supporting plane for the gauge then gives its gradient. [Positivity on a ray](P21481/GaugePosOnRay.lean) needs no interior ball centered at zero. The almost everywhere statement and the joint measure formula require further work.

### Exceptional sets in radial coordinates

[HomogeneousPairAE](P21481/HomogeneousPairAE.lean) discharges the pointwise regularity hypotheses for almost every source point. Both marginals are absolutely continuous. The support function is differentiable almost everywhere in the target space, and its homogeneity transfers differentiability to the unit direction. The gauge is a differentiable power of the height away from its zero set.

### Joint radial law

[JointRadialLaw](P21481/JointRadialLaw.lean) tests the law against every nonnegative measurable function of gauge radius and target direction. The factor sphereFactor converts the Haar sphere measure to probability area. The substitution $r=(d+1)ρ^d/h(θ)$ contributes the factor $d(d+1)ρ^{d-1}/h(θ)$.

[ReciprocalSupportFinite](P21481/ReciprocalSupportFinite.lean) uses the finite mass of the unit section available from the projected volume identity. The target region $r<1/h(θ)$ pulls back inside that section almost everywhere. Polar integration therefore bounds the integral of $1/h$. The proof allows the support function to vanish on an exceptional set.

### The tangential trace calculation

[RadialTrace](P21481/RadialTrace.lean) evaluates the trace directly on the image of the adjoint of the derivative of radial projection. The rank-one term of the inverse Hessian drops out there. [GaugeUpdateEnergy](P21481/GaugeUpdateEnergy.lean) verifies positivity by testing the old quadratic form on a vector with its radial component removed. Applying the inverse to the radial direction gives the cutoff energy and cancellation of the cross term. Both statements use explicit linear identities. Existence of the Alexandrov Hessians and the derivation of those identities almost everywhere are separate steps.

### Inverse Hessians at transported pairs

[SecondExpansionSlopes](P21481/SecondExpansionSlopes.lean) tests a single secant along the slope residual. Its length uses a scale just above the displacement norm, allowing the estimate to include zero displacement. [InverseSlopeExpansions](P21481/InverseSlopeExpansions.lean) composes the two estimates using an arbitrary supporting slope at each nearby point. The resulting linear error is little-o of the displacement, so it vanishes. [InverseHessiansAE](P21481/InverseHessiansAE.lean) transfers the two exceptional sets by absolute continuity.

### Support Hessians in almost every direction

The unit sphere itself has zero ambient volume. [AERayWitness](P21481/AERayWitness.lean) shows that almost every ray contains a point of the full-measure set. Homogeneity then transports the expansion to unit radius. The same contact point supports every positive multiple of the direction, so the uniform slope estimate forces the radial derivative of the gradient to vanish.

### Angular inverse Hessian

For positive support, [HomogeneousDualContact](P21481/HomogeneousDualContact.lean) identifies a supporting slope of the conjugate by maximizing over radii. The closed epigraph permits a contact on the boundary of the projected domain. [DualSelectionChain](P21481/DualSelectionChain.lean) differentiates the product of the optimizing radius and a contact point. The uniform slope estimates work for any selection. [AngularInverseAE](P21481/AngularInverseAE.lean) transfers the support expansion to unit radius and identifies the inverse on the same full-measure set as the transport identities.

### Trace and cutoff formulas for the power potential

[PowerSlopeFromHeight](P21481/PowerSlopeFromHeight.lean) proves convexity of the power potential on the open domain for exponents at least one. At positive gauge radius a rescaling of any supporting slope of the original height gives a supporting slope of the new potential. [PowerHessianChain](P21481/PowerHessianChain.lean) differentiates this selection at points of quadratic approximation. [AngularTraceAE](P21481/AngularTraceAE.lean) combines this with the angular inverse and the derivative of radial projection. For each fixed exponent greater than one it proves strict positivity of the new Hessian, the tangential trace identity, radial cutoff energy and cancellation of the cross term. The integrated variance inequality remains open.

### Spherical trace by finite rotations

For each ordered pair of coordinate axes, rotate by twice the arctangent of the step and scale by one plus its square. Diagonal pairs only scale. Subtract the supporting linear function and divide the sum by four times the squared step. [SpinGap](P21481/SpinGap.lean) shows that this expression is nonnegative and independent of the choice of contact. By rotational invariance its [integral](P21481/IntegralSpinGap.lean) is exactly $(k-1)\int h$ for every positive step. At a point of second expansion the radial kernel and the [sum of tangent quadratic forms](P21481/TurnQuadraticSum.lean) identify the limit with the Hessian trace. [Fatou’s lemma](P21481/SphereTraceBound.lean) gives the upper bound, allowing a singular part and including dimension one. [SupportSphericalTrace](P21481/SupportSphericalTrace.lean) uses the explicit Alexandrov input only to identify the density almost everywhere.

### Comparing dimensions

[IntegralSupportTrace](P21481/IntegralSupportTrace.lean) gives the real integral bound. Nonnegativity of its right side follows from the finite rotation identity at step one. [AngularVarianceComparison](P21481/AngularVarianceComparison.lean) works with a general center. Subtracting a linear function of zero spherical mean leaves a nonnegative square. The two dimension bounds force this square to vanish almost everywhere. A constant tangent vector is [necessarily zero](P21481/TangentConstZero.lean) by full support of spherical measure. [RadialContactOfVariance](P21481/RadialContactOfVariance.lean) displays the remaining lower bound and integrability hypotheses explicitly.

### From radial contacts to a ball

[HomogeneousBallOfVariance](P21481/HomogeneousBallOfVariance.lean) isolates the missing lower bound in (angular). Under the stated transport and finiteness hypotheses the weighted square is [integrable](P21481/AngularVarianceIntegrable.lean) for every center. The gradient lies in the compact body almost everywhere, so the integrand is dominated by a constant times the reciprocal support.

The [geometric implication](P21481/BallOfRadialContacts.lean) uses no variance estimate. Almost everywhere radial contact extends to every direction by continuity and closedness. This gives a continuous choice of subgradient off the origin and therefore a derivative. The quotient of the support function by the norm has [zero derivative](P21481/RadialQuotientDeriv.lean). In dimension at least two the punctured space is connected, so the support is constant on the unit sphere. The body contains the entire sphere of that radius, hence its convex hull. The reverse inclusion follows from the support bound.

### Radial integration in the position test

[JointAngularTest](P21481/JointAngularTest.lean) separates a radial density from any measurable angular observable. Write $M=Γ(d/b)/b$. For $0<b<d$, [the two radial integrals](P21481/GaugeMassIntegral.lean) against $ρ^{d-1}e^{-ρ^b}$ give $M$ for the constant function and $M/(d-b)$ for $1/(bρ^b)$. This uses the Gamma recurrence and works before the projected dimension is known.

[JointPositionVariance](P21481/JointPositionVariance.lean) evaluates the integral for any fixed center. In [JointTraceEnergy](P21481/JointTraceEnergy.lean) the support factor cancels the reciprocal support in the directional law. With positive finite transport constant, [HomogeneousBallOfPosition](P21481/HomogeneousBallOfPosition.lean) cancels the remaining factors and takes the limit as $b$ decreases to one. Its hypothesis still requires the weighted position inequality for the same center for every $1<b<d$. The nonsmooth variance theorem and the limiting position test remain open.

### Regularizing the position test

Use $Z_η(y)=y/(ρ(y)+η)$ for $η>0$. The epigraph description puts each test in the compact body. A difference estimate using the local Lipschitz bound for the gauge proves [admissibility](P21481/SoftPositionTest.lean), including at the origin when it belongs to the domain.

The [derivative](P21481/SoftPositionDerivative.lean) splits into the old tangential derivative scaled by $ρ/(ρ+η)$ and a rank-one term. In the [weighted energy](P21481/SoftPositionEnergyAE.lean) the mixed terms vanish. The extra scalar coefficient is bounded by $1/(b(b-1)ρ^b)$ and tends to zero pointwise off the origin. The [integrated error vanishes](P21481/JointSoftErrorZero.lean) by dominated convergence. [Fatou’s lemma](P21481/SoftPositionLimit.lean) allows moving centers.

[HomogeneousBallOfSoftPosition](P21481/HomogeneousBallOfSoftPosition.lean) states the remaining conditions explicitly. In particular, the estimates for regularized tests and convergence of their centers to a common limit still need proofs.

### Independent centers in the regularized estimates

Suppose every position test has norm at most $R$. A center of norm greater than $2R$ can be replaced by zero without increasing any squared distance. Thus [a subsequence of centers](P21481/SoftCenterSubsequence.lean) converges in the closed ball of radius $2R$ for each fixed exponent. The limiting points may differ.

[AngularMinimum](P21481/AngularMinimum.lean) applies Fatou’s lemma to prove lower semicontinuity of the weighted angular squared distance as a function of the center. Its minimum on the same ball works simultaneously for every exponent because [the radial integral factors out](P21481/PositionCenterComparison.lean). [HomogeneousBallOfFreeCenters](P21481/HomogeneousBallOfFreeCenters.lean) therefore only needs the existence of a center for each regularized estimate. Those estimates remain open.

### From a weighted variance estimate to the projected ball

The two projected density alternatives imply [log concavity](P21481/ProjectedWeightLogConcave.lean). A supporting plane for the negative logarithm bounds the weight above on the bounded section, proving [finite mass](P21481/LogWeightSectionFinite.lean). The [finite conjugate](P21481/GaugeFiniteConjugate.lean) follows from the compact section and superlinear growth.

[TransportDirectionAE](P21481/TransportDirectionAE.lean) transfers null sets from the sphere to transported directions. [Trace uniqueness](P21481/SecondExpansionTraceEq.lean) identifies the chosen spherical trace density at these points. The [conditional proof](P21481/HomogeneousBallOfWeightedVariance.lean) applies the general variance proposition to every regularized position test, bounds the weighted energy by the main term plus an integrable error, and uses the independent-center reduction.

### From open domains to convex bodies

[WeightedVarianceOfCompact](P21481/WeightedVarianceOfCompact.lean) reduces the open-domain variance estimate to [CompactVarianceBound](P21481/CompactVarianceBound.lean). Inner parallel sets cut off by closed balls exhaust the domain. Clipping and subsequence extraction allow the minimizing constants to vary before Fatou passes to the limit. For later smoothing, the infimum of the potential plus a distance penalty gives a [convex](P21481/DistanceExtensionConvex.lean) [Lipschitz extension](P21481/DistanceExtensionLipschitz.lean). The estimate on compact bodies remains open.
