import P21481.DualPairs
import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E]

/-- Inverse mass formula. No measurability of the slope image is required. -/
theorem dual_slope_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ConvexOn ℝ (ball (0:E) 1) u) {A : Set E} (hA : MeasurableSet A) :
    rankLaw μ (slopeImage univ (dualBall u) A) = (rankLaw μ).map (gradient u) A := by
  rw [Measure.map_apply (gradient_measurable u) hA]
  apply measure_congr
  filter_upwards [rank_differentiable_ae μ hc,
    show ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 from ae_restrict_mem measurableSet_ball] with x hd hx
  apply propext
  constructor
  · rintro ⟨y,hy,hs⟩
    change gradient u x ∈ A
    rwa [gradient_eq_slope isOpen_ball hx hd ((dual_pair_iff hc hx).mp hs)]
  intro h
  exact ⟨gradient u x,h,dualBall_slope hc hx (gradient_slope isOpen_ball hc hx hd)⟩
end P21481
