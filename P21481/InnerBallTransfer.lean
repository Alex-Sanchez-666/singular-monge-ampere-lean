import P21481.BodyGain
import P21481.ConvexSupport
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem inner_ball_transfer {K L : NonemptyCompacts E} (hc : Convex ℝ (L : Set E))
    {y : E} {r : ℝ} (hb : closedBall y r ⊆ (K : Set E)) (hd : dist K L < r) :
    y ∈ L := by
  by_contra h
  obtain ⟨f,b,hb',hy⟩ := geometric_hahn_banach_closed_point hc L.isCompact.isClosed h
  let z := (InnerProductSpace.toDual ℝ E).symm f
  have he (q : E) : ⟪q,z⟫ = f q := by
    rw [real_inner_comm z q,InnerProductSpace.toDual_symm_apply]
  obtain ⟨p,hp,hm⟩ := (bodyGain_greatest L z 0).1
  have ht : ⟪p,z⟫ < ⟪y,z⟫ := by rw [he,he]; exact (hb' p hp).trans hy
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h0; simp [h0] at ht)
  have hr := dist_nonneg.trans hd.le
  have hq : y + (r/‖z‖) • z ∈ (K : Set E) := by
    apply hb
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hz.ne']
  have hh : ⟪y + (r/‖z‖) • z,z⟫ - 0 ≤ bodyGain K z 0 := (bodyGain_greatest K z 0).2 ⟨_,hq,rfl⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sq,← mul_assoc,div_mul_cancel₀ _ hz.ne'] at hh
  change ⟪p,z⟫ - 0 = _ at hm
  linarith [bodyGain_le_dist K L z 0,mul_lt_mul_of_pos_right hd hz]

end P21481
