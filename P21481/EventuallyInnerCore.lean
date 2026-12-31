import P21481.InnerCore
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem eventually_innerCore {D : Set E} (ho : IsOpen D) {x : E} (hx : x ∈ D) :
    ∀ᶠ n in atTop, x ∈ interior (innerCore D n) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hp : 0 < ε/2 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (dist x 0 + ε/2)),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hp)] with n hn ht
  change dist x 0 + ε/2 ≤ (n:ℝ) at hn
  change 1 / (n+1:ℝ) < ε/2 at ht
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε/2,hp,?_⟩)
  intro y hy
  have hy' := mem_ball.mp hy
  refine ⟨mem_closedBall.mpr ((dist_triangle y x 0).trans (by linarith)),?_⟩
  intro z hz
  apply hsub
  exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hz]))

end P21481
