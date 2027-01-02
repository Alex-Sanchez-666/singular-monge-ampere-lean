import P21481.BLCostBound
import P21481.BLVarianceCost
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} {F g A : E → ℝ}

open scoped NNReal

/-- Local second variation. The center is arbitrary subject to centering,
and the bound on the symmetric second difference is only needed locally. -/
theorem bl_variance_of_gap_limit {K : ℝ≥0} {m c : ℝ}
    (hF : Continuous F) (hg : LipschitzWith K g) (hR : 0 < R)
    (hz : (∫ x in ball (0:E) R, Real.exp (-F x) * (g x - c) ∂μ) = 0)
    (hm : 0 < m)
    (h : ∀ x ∈ ball (0:E) R, ∀ v : E, ‖v‖ ≤ R →
      m * ‖v‖^2 ≤ F (x+v) + F (x-v) - 2*F x)
    (ht : ∀ᵐ x ∂μ.restrict (ball (0:E) R),
      Tendsto (fun t => blCost F g R t x) (𝓝[>] 0) (𝓝 (A x))) :
    (∫ x in ball (0:E) R, Real.exp (-F x) * (g x - c)^2 ∂μ) ≤
      ∫ x in ball (0:E) R, Real.exp (-F x) * A x ∂μ := by
  refine bl_variance_of_cost μ (g:=fun x => g x - c) hF (hg.continuous.sub continuous_const)
    hz hR (blCost F g R) (M:=2*K*(2*K/m)) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t hpos
  have hp : 0 < t := hpos
  refine ⟨bl_cost_continuous hF hg.continuous R t,
    fun x hx => bl_cost_bound hF hg hR hm hp (h x hx),?_⟩
  intro x hx y hy
  rw [sub_sub_sub_cancel_right]
  exact bl_cost_midpoint hF hg.continuous hR hp x hx y hy
end P21481
