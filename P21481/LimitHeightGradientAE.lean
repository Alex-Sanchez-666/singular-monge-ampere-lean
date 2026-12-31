import P21481.LimitHeightGradient
import P21481.LimitHeightConvex
import P21481.AeDiffConvexInterior
open MeasureTheory
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : ℕ → E → ℝ} {A : ℕ → ℝ → NonemptyCompacts E} {B : ℝ → NonemptyCompacts E}
  [MeasurableSpace E] [BorelSpace E]

theorem limit_height_gradient_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ∀ i, ConvexOn ℝ univ (u i)) (h0 : ∀ i, u i 0 = 0)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t))) {v : ℝ} (hv : 0 < v) :
    ∀ᵐ y ∂μ, y ∈ interior (B v : Set E) →
      Tendsto (fun i => gradient (entireDual (u i)) y) atTop (𝓝 (gradient (limitHeight B) y)) := by
  have hd := ae_diff_convex_interior μ (limit_height_convex hc h0 ha hA)
  rw [(heightDomain_open B).interior_eq] at hd
  have hi := ae_all_iff.mpr (fun i => ae_diff_convex_interior μ (entireDual_convex (u i) v))
  filter_upwards [hd,hi] with y hy hi' hm
  exact limit_height_gradient hc h0 ha hA hv hm (hy ⟨v,hv,hm⟩) hi'

end P21481
