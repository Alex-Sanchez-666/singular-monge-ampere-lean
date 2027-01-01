import P21481.DualEffective
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

omit [FiniteDimensional ℝ E] in
theorem even_linear_lower {f : E → ℝ} (hn : ∀ x, 0 ≤ f x)
    (he : ∀ x, f (-x) = f x)
    (hi : (interior (sectionAt univ f 1)).Nonempty) :
    ∃ B > (0:ℝ), ∀ x, ‖x‖ ≤ B*(1+f x) := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  refine ⟨2/r,by positivity,?_⟩
  intro x
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    have h0 := hn 0
    positivity
  have hp := norm_pos_iff.mpr hx
  let y := (r/2/‖x‖) • x
  have hy : ‖y‖ = r/2 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have h1 := hb (show a+y ∈ ball a r by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,hy]; linarith) x (mem_univ _)
  have h2 := hb (show a-y ∈ ball a r by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,hy]
    linarith) (-x) (mem_univ _)
  have hi' : ⟪y,x⟫ = r/2 * ‖x‖ := by
    unfold y
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,
      ← mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [inner_add_left,hi'] at h1
  rw [inner_neg_right,inner_sub_left,hi',he] at h2
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  linarith

end P21481
