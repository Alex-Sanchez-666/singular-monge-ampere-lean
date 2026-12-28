# P21481 · Lean 4
Partial formalization of [A singular Monge–Ampère equation and the center-outward median](https://doi.org/10.5281/zenodo.25606870), v4. All four main theorems remain open. See ROADMAP.md. Run lake build with Lean 4.34.1.

## Verified steps
- P21481.local_rates (namespace P21481, file Local.lean). For a normalized potential, a power bound on all small conjugate sections gives the two pointwise bounds of introduction.tex, eq:localrate, at slopes with norm product at most the height cutoff. Deriving the section bound from the measure comparison remains open.
- Source archive SHA-256 d9196e06c70c01383e54853d45eb64296fa999d3eb3ad03efc15304085d8c20d. Lean proofs developed with Codex.
- Cutoff.lean removes the height restriction by shrinking any offending slope into the last bounded section. The section estimate is still a hypothesis.
- Regions.lean proves compactness and Hausdorff convergence in uniqueness.tex (lem:regions) for closed locally bounded relations with nonempty central fiber. The transport identity remains open.
- Ray.lean proves the quadratic positivity and block determinant in ray.tex (eq:HessianH and eq:detH), and the four-dimensional density factor decreases from 1 to 1/25. The actual Hessian computation and transport map remain open.
- Diameter.lean obtains the matching lower bound from linear mass growth using Haar volume of closed balls. Together with the section estimate this yields the sharp two-sided diameter rate for closed rank balls.
- Derivative.lean gives the zero Fréchet derivative under the section estimate and nearby existence of supporting slopes.
- Contact.lean proves the disk test and transverse estimate, then separately excludes equality in the dimension bound given the two tube volume estimates with vanishing error. Blow-up and construction of the comparison sets are open.

[Statement inventory](Claims.md) lists 39 results in source order. None is yet claimed in full.
- Support, Graph and ConvexRegions prove the first sentence of lem:regions for a convex potential on the open unit ball, including all radii below one. Support uses strict epigraph separation and Riesz representation.
- Radial proves eq:source gives mass r on both open and closed rank balls. Comparison derives the required linear bounds on region volume from the full Alexandrov comparison on Borel sets.
- Normalize transports slope images, volume and diameter under subtraction of a supporting plane.

## Main local reduction

[Reduction.lean](P21481/Reduction.lean) gives the full target LocalRegularity and proves local_of_section_estimate. Its one outstanding analytic input, SectionEstimate, is uniform in small heights for each normalized potential. The bound includes height zero, so it also requires the singleton result. The proof does not assume differentiability, slope existence, or a ball mass estimate separately.

## Rank zero

- Sections.lean establishes compact convex sections and slab constraints from a segment of minima.
- Packing and Boundary prove the O(t) boundary contribution in uniqueness.tex by a finite covering and disjoint translates. If a unit maximizing rank has inner product above 1/2 with e, adding 2t e takes its slope out of the section. Copies of this exit layer spaced by 2t e cannot intersect by convexity. At least 1/t copies fit in a fixed ball.
- Inverse.lean derives the inverse image mass and conditional law under almost sure uniqueness of the corresponding rank. Verification of this hypothesis for the transport potential is pending.
- Slab, Annulus and Dyadic prove the interior radial slab bound C t log(e/t) by a scaled translation estimate on each annulus. Contract covers the midpoint image by boundary slopes and slab slopes, with the exact volume factor.
