import P21481.MedianZoomInterior
import P21481.MedianImageLimit
import P21481.MedianProfileBall
import P21481.MedianZoomRegion
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {X : Set E} {p u : E → ℝ}

theorem median_tangent_geometry {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) {R : ℝ} (hr : 0 < R)
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l) :
    gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 ∧
    Tendsto (fun i => hausdorffDist
      ((fun y => ((a i)^((d:ℝ)⁻¹))⁻¹ • (y-gradient u 0)) ''
        slopeRegion (slopes (ball 0 1) u) (a i)) (closedBall 0 R)) l (𝓝 0) := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:E) 1)).mp hl.tendstoLocallyUniformlyOn
  obtain ⟨_,_,hm,hs,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
  have h := range_topology hd he hc hlaw ho hX hfull hb rock
  obtain ⟨hi,hf⟩ := medianZoom_interior_of_limit ha h ho hX hm hr hu
  refine ⟨hi,hf,?_⟩
  have hp := median_image_limit hu
  rw [medianProfile_ball (by omega : 0 < d) hr] at hp
  apply hp.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (tendsto_nhds_of_tendsto_nhdsWithin ha).eventually (gt_mem_nhds zero_lt_one)] with i h1 h2
  rw [medianZoom_region d h1 h2 (fun _ hx => quantile_singleton hc hlaw ho hX hfull hb rock hs hx)]
end P21481
