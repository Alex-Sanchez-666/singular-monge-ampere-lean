import P21481.RadialContactAll
import P21481.ContinuousSlopeHasFDerivAt
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_support_deriv (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, bodyGain K θ 0 • (θ:E) ∈ (K:Set E))
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z => bodyGain K z 0)
      (innerSL ℝ ((bodyGain K x 0 / ‖x‖) • polarUnit x)) x := by
  have he : bodyGain K x 0 / ‖x‖ = bodyGain K (polarUnit x) 0 := by
    rw [polarUnit,bodyGain_radial K x (by positivity),sub_zero,div_eq_inv_mul]
  rw [he]
  apply continuous_slope_hasFDerivAt (p := fun z => bodyGain K (polarUnit z) 0 • polarUnit z)
  · exact ((bodyGain_rank_continuous K 0).continuousAt.comp (polarUnit_continuous hx)).smul
      (polarUnit_continuous hx)
  · filter_upwards [eventually_ne_nhds hx] with z hz
    exact radial_contact_all μ K ha hz

end P21481
