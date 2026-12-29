import P21481.FiberReach
import P21481.FiberStop
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

theorem stopping_height_limit (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (q : SectionBlowup u d) (hD : closedBall (0:E) q.R ⊆ D)
    {j : Fin d} (hj : q.k ≤ j.val) {M : ℝ} (hM : 0 < M) (s : ∀ n, FiberStop q M n) :
    Tendsto (fun n => q.t n * (s n).v / (q.p n).l j) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [short_fiber_reach ho hc hu hn hma q hD hj hM (half_pos hε)] with n h
  obtain ⟨ht,x,hx,hm,hy⟩ := h
  have ht0 := (q.heights n).1
  have hv := (s n).minimal _ ((one_le_div ht0).mpr ht) x hx hm (by
    rw [mul_div_cancel₀ _ ht0.ne']
    exact hy)
  have hp : 0 < (s n).v := by linarith [(s n).height]
  have hl := (q.p n).pos j
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ hl,mul_comm (q.t n)]
  exact (le_div_iff₀ ht0).mp hv
end P21481
