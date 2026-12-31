import P21481.InnerBallTransfer
import P21481.BodyLimit
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}

theorem eventual_body_inner_ball (ht : Tendsto K atTop (𝓝 L))
    (hc : ∀ i, Convex ℝ (K i : Set E)) {x : E} (hx : x ∈ interior (L : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, closedBall x r ⊆ (K i : Set E) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [ht (ball_mem_nhds L (half_pos hr))] with i hi
  intro y hy
  apply inner_ball_transfer (K := L) (hc i) _ (by rw [dist_comm]; exact mem_ball.mp hi : dist L (K i) < r/2)
  intro z hz
  apply hb
  rw [mem_closedBall] at hy hz ⊢
  linarith [dist_triangle z y x]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem eventual_body_outside (ht : Tendsto K atTop (𝓝 L)) {x : E} (hx : x ∉ L) :
    ∀ᶠ i in atTop, x ∉ K i := by
  have hd := ((TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const x).continuous.tendsto
    L).comp ht
  have hp : 0 < infDist x L := lt_of_le_of_ne infDist_nonneg
    (Ne.symm (mt (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr hx))
  filter_upwards [hd.eventually (lt_mem_nhds hp)] with i hi hm
  exact hi.ne' (infDist_zero_of_mem hm)

end P21481
