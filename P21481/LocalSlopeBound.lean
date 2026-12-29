import P21481.Graph
import P21481.Normalize
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

theorem slopes_locally_bounded {D : Set E} (hc : ConvexOn ℝ D u)
    (hx : x ∈ interior D) :
    ∃ V ∈ 𝓝 x, V ⊆ D ∧ ∃ M : ℝ, 0 < M ∧ slopeImage D u V ⊆ ball (0:E) M := by
  obtain ⟨r,hr,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  have hcont := ((hc.subset interior_subset hc.1.interior).continuousOn isOpen_interior).mono hD
  obtain ⟨B,hB,h⟩ := ((isCompact_closedBall x r).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  have hb (z : E) (hz : z ∈ closedBall x r) : |u z| ≤ B := by
    simpa using h (u z) ⟨z,hz,rfl⟩
  have hs := hD.trans interior_subset
  refine ⟨closedBall x (r/2),closedBall_mem_nhds _ (half_pos hr),
    (closedBall_subset_closedBall (half_le_self hr.le)).trans hs,
    2*B/(r/2)+1,by positivity,?_⟩
  rintro p ⟨w,hw,hp⟩
  have hw' := mem_closedBall.mp hw
  have hsub : closedBall w (r/2) ⊆ closedBall x r := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z w x,mem_closedBall.mp hz])
  rw [mem_ball,dist_zero_right]
  apply lt_of_le_of_lt _ (lt_add_one _)
  refine slope_norm_le_osc_div (half_pos hr) (by positivity) (hsub.trans hs) ?_ hp
  intro z hz
  linarith [(abs_le.mp (hb z (hsub hz))).2,(abs_le.mp
    (hb w (mem_closedBall.mpr (hw'.trans (half_le_self hr.le))))).1]
end P21481
