import P21481.BodyGainLimit
import P21481.BodyGainRank
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

omit [FiniteDimensional ℝ E] in
theorem plane_ball_gain (V : Submodule ℝ E) {K : NonemptyCompacts E}
    {r : ℝ} (hr : 0 ≤ r) (he : (K : Set E) = V.subtype '' closedBall 0 r)
    {x : E} (hx : x ∈ V) : bodyGain K x 0 = r * ‖x‖ := by
  apply le_antisymm
  · obtain ⟨z,hz,ha⟩ := (bodyGain_greatest K x 0).1
    rw [he] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    change ⟪(w:E),x⟫ - 0 = _ at ha
    rw [← ha,sub_zero]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hw) (norm_nonneg _))
  have h (y : E) (hy : y ∈ V) (hb : ‖y‖ ≤ r) : ⟪y,x⟫ - 0 ≤ bodyGain K x 0 := by
    apply (bodyGain_greatest K x 0).2
    refine ⟨y,?_,rfl⟩
    rw [he]
    exact ⟨⟨y,hy⟩,mem_closedBall_zero_iff.mpr hb,rfl⟩
  by_cases hz : x = 0
  · subst x
    simpa using h 0 V.zero_mem (by simpa using hr)
  have hp := norm_pos_iff.mpr hz
  have ha := h ((r/‖x‖) • x) (V.smul_mem _ hx) (by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr hp.le),div_mul_cancel₀ _ hp.ne'])
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sub_zero,pow_two,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne'] at ha
  exact ha

end P21481
