import P21481.ConvexRegions
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

theorem rank_fiber_compact (hc : ConvexOn ℝ (ball (0:E) 1) u) (hx : x ∈ ball (0:E) 1) :
    IsCompact (slopes (ball 0 1) u x) := by
  have he : slopes (ball 0 1) u x =
      ⋂ z : ball (0:E) 1, {p : E | u x + ⟪p,(z:E)-x⟫ ≤ u z} := by
    ext p
    simp [slopes]
  have hcl : IsClosed (slopes (ball 0 1) u x) := by
    rw [he]
    exact isClosed_iInter fun _ =>
      isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const
  have h : ‖x‖ < 1 := by simpa using hx
  exact (unitBall_slopeRegion_compact hc h).of_isClosed_subset hcl
    (fun _ hp => ⟨x,le_rfl,hp⟩)
end P21481
