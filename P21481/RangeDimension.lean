import P21481.ContactDimension
import P21481.NormalSpan
import P21481.RangeTopology
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}


theorem range_dimension {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) :
    2 * Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) < d - 1 := by
  obtain ⟨hma,_,_,hm,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have hz : (0:E) ∈ ball (0:E) 1 := mem_ball_self one_pos
  have hp : gradient u 0 ∈ slopes (ball 0 1) u 0 := by simp [hm]
  have h := contact_dimension μ (by omega) isOpen_ball hz (normalized_convex hc (gradient u 0))
    (normalized_zero u _) (normalized_nonneg hp) (comparable_normalized hma _)
  have heq : {x ∈ ball (0:E) 1 | normalized u (gradient u 0) x = 0} =
      ball (0:E) 1 ∩ outerNormals X (gradient u 0) := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff]
    exact and_congr_right fun hx => (normalized_contact_iff hz hp hx).trans
      (median_fiber hc hlaw ho hX hfull hb rock hm hx)
  rwa [heq,normal_span_ball,he] at h

theorem low_dimension_full_range {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) (hd3 : d ≤ 3) :
    gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
      QuantileHomeomorphism u (ball (0:E) 1) X := by
  have hj := range_dimension hd he hc hlaw ho hX hfull hb rock
  have hz : Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) = 0 := by omega
  obtain ⟨_,_,hcl,hm,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have hi : gradient u 0 ∈ X := by
    by_contra hn
    have hne : X.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hcl
      exact hcl
    obtain ⟨n,hN,hn0⟩ := boundary_normal ho hX hne hn
    have h : n ∈ Submodule.span ℝ (outerNormals X (gradient u 0)) := Submodule.subset_span hN
    rw [Submodule.finrank_eq_zero.mp hz] at h
    exact hn0 h
  refine ⟨hi,?_,(range_topology hd he hc hlaw ho hX hfull hb rock).2.2.2.1 hi⟩
  rw [rank_image hc hlaw ho hX hfull hb rock hm]
  ext x
  simp [hi]
end P21481
