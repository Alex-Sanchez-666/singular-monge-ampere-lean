import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fixed_projection_ball (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hk : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (V : Submodule ℝ E) (W : ℝ → Submodule ℝ E) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun t => (W t).starProjection) atTop (𝓝 V.starProjection))
    (hp : ∀ᶠ t in atTop, closedBall 0 (c * diam (sectionAt univ f t)) ⊆
      (W t).orthogonalProjectionOnto '' sectionAt univ f t) :
    ∀ᶠ t in atTop, closedBall 0 (c/2 * diam (sectionAt univ f t)) ⊆
      V.orthogonalProjectionOnto '' sectionAt univ f t := by
  filter_upwards [eventually_gt_atTop 0,hp,Metric.tendsto_nhds.mp ht
    (c/(2*(1+c))) (by positivity)] with t h hproj hdist
  simpa only [mul_one] using projected_ball_between (W t) V hn hk h
    (le_refl (1:ℝ)) (show t ∈ Icc t (1*t) by simp) hc hproj hdist.le

end P21481
