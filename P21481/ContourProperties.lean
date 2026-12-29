import P21481.ContourFrontier
import P21481.ContourIntersection
import P21481.InteriorContours
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem quantile_contour_properties {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) :
    let C := slopeRegion (slopes (ball 0 1) u)
    let Γ := fun a : ℝ => gradient u '' sphere (0:E) a
    ∀ a : ℝ, 0 < a → a < 1 →
      C a = gradient u '' closedBall (0:E) a ∧ frontier (C a) = Γ a ∧
      (gradient u 0 ∈ X → Nonempty (closedBall (0:E) a ≃ₜ C a) ∧
        gradient (dualBall u) '' Γ a = sphere (0:E) a) ∧
      (gradient u 0 ∈ frontier X → gradient u 0 ∈ Γ a ∧
        ∀ b : ℝ, 0 < b → b < 1 → a ≠ b → Γ a ∩ Γ b = {gradient u 0}) := by
  intro C Γ a ha ha'
  obtain ⟨_,_,hcl,hm,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have ht := range_topology hd he hc hlaw ho hX hfull hb rock
  have hreg : C a = gradient u '' closedBall (0:E) a := by
    ext y
    constructor
    · rintro ⟨x,hx,hy⟩
      have hh := mem_closedBall_zero_iff.mpr hx
      rw [quantile_singleton hc hlaw ho hX hfull hb rock hm (closedBall_subset_ball ha' hh),
        mem_singleton_iff] at hy
      exact ⟨x,hh,hy.symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,mem_closedBall_zero_iff.mp hx,by
      rw [quantile_singleton hc hlaw ho hX hfull hb rock hm (closedBall_subset_ball ha' hx)]
      exact mem_singleton _⟩
  rw [hreg]
  exact ⟨rfl,contour_frontier ht ho hX hcl ha ha',fun hi => interior_contours ht hi ha',
    fun h => ⟨contour_contains_median ht ho hX h ha ha',
      fun _ h1 h2 h3 => contour_intersection ht ho hX h ha ha' h1 h2 h3⟩⟩
end P21481
