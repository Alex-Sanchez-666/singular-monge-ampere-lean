import P21481.PlaneBallGain
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem projected_ball_gain (V : Submodule ℝ E)
    {K : NonemptyCompacts E} {r : ℝ} (hr : 0 ≤ r)
    (he : (K : Set E) = V.subtype '' closedBall 0 r) (x : E) :
    bodyGain K x 0 = r * ‖V.starProjection x‖ := by
  rw [← plane_ball_gain V hr he (V.starProjection_apply_mem x)]
  have eq (z : E) (hz : z ∈ (K : Set E)) : ⟪z,V.starProjection x⟫ = ⟪z,x⟫ := by
    rw [he] at hz
    obtain ⟨w,_,rfl⟩ := hz
    change ⟪(w:E),V.starProjection x⟫ = ⟪(w:E),x⟫
    rw [← V.inner_starProjection_left_eq_right,V.starProjection_eq_self_iff.mpr w.property]
  apply le_antisymm
  · obtain ⟨z,hz,ha⟩ := (bodyGain_greatest K x 0).1
    apply (bodyGain_greatest K (V.starProjection x) 0).2
    refine ⟨z,hz,?_⟩
    change ⟪z,V.starProjection x⟫ - 0 = _
    rw [eq z hz]
    exact ha
  obtain ⟨z,hz,ha⟩ := (bodyGain_greatest K (V.starProjection x) 0).1
  apply (bodyGain_greatest K x 0).2
  refine ⟨z,hz,?_⟩
  change ⟪z,x⟫ - 0 = _
  rw [← eq z hz]
  exact ha

end P21481
