import P21481.RealizeNormalDimension
import P21481.RangeDimension
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}



open scoped ContDiff
/-- Range theorem relative to the given transport and the slope sum rule. -/
theorem distribution_range {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) :
    gradient u 0 ∈ closure X ∧ RangeTopology u X ∧
    2 * Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) < d - 1 ∧
    ∀ j : ℕ, 2*j < d-1 →
    ∃ (X : Set E) (H : E → ℝ) (F : E → E) (p : E → ℝ) (c C : ℝ),
      0 < c ∧ c ≤ C ∧ RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧
      Bornology.IsBounded X ∧ StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧
      (∀ y ∈ X, c ≤ p y ∧ p y ≤ C) ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient (supportConjugate X H) 0))) = j := by
  obtain ⟨_,_,hcl,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  refine ⟨hcl,range_topology hd he hc hlaw ho hX hfull hb rock,
    range_dimension hd he hc hlaw ho hX hfull hb rock,?_⟩
  intro j hj
  exact realize_normal_dimension μ j (by rwa [he])
end P21481
