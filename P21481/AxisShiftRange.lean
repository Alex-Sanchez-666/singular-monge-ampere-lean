import P21481.AxisShift
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

theorem CollapseAxis.shift_avoids (h : CollapseAxis N p n) (hx : x ∉ N)
    (hr : 0 ≤ r) : axisShift N p n x ≠ r • n := by
  intro he
  have ht : x = (r-axisWeight N p x) • n := by
    rw [sub_smul,← he,axisShift,add_sub_cancel_right]
  have hh : r-axisWeight N p x < 0 := lt_of_not_ge fun hle => hx (ht.symm ▸ h.scale hle h.axis)
  have hi : ⟪p,x⟫ < 0 := by
    rw [ht,real_inner_smul_right]
    exact mul_neg_of_neg_of_pos hh h.pole_pos
  have hw : axisWeight N p x = 0 := by simp [axisWeight,max_eq_left hi.le]
  linarith

theorem CollapseAxis.shift_onto (h : CollapseAxis N p n)
    (hy : ∀ t : ℝ, 0 ≤ t → y ≠ t • n) :
    ∃ x ∉ N, axisShift N p n x = y := by
  let b := max 0 ⟪p,y⟫ / ⟪p,n⟫
  have hb : 0 ≤ b := div_nonneg (le_max_left _ _) h.pole_pos.le
  let f := fun t : ℝ => t * infDist (y-t • n) N - (max 0 ⟪p,y-t • n⟫)^2
  have hc : Continuous f := by
    have hu : Continuous (fun t : ℝ => y-t • n) := by fun_prop
    exact (continuous_id.mul ((continuous_infDist_pt N).comp hu)).sub
      ((continuous_const.max (continuous_const.inner hu)).pow 2)
  have h0 : f 0 ≤ 0 := by simp [f]
  have h1 : 0 ≤ f b := by
    have hh : ⟪p,y-b • n⟫ ≤ 0 := by
      rw [inner_sub_right,real_inner_smul_right,show b*⟪p,n⟫ = max 0 ⟪p,y⟫ from
        div_mul_cancel₀ _ h.pole_pos.ne']
      exact sub_nonpos.mpr (le_max_right _ _)
    simp only [f,max_eq_left hh,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact mul_nonneg hb infDist_nonneg
  obtain ⟨t,ht,hf⟩ := intermediate_value_Icc hb hc.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f b) from ⟨h0,h1⟩)
  let x := y-t • n
  have he : t * infDist x N = (max 0 ⟪p,x⟫)^2 := sub_eq_zero.mp hf
  have hx : x ∉ N := by
    intro hx
    have hn : x ≠ 0 := sub_ne_zero.mpr (hy t ht.1)
    have hi := h.pos hx hn
    rw [infDist_zero_of_mem hx,mul_zero,max_eq_right hi.le] at he
    exact (sq_pos_of_pos hi).ne he
  refine ⟨x,hx,?_⟩
  rw [axisShift,axisWeight,← he,mul_div_cancel_right₀ _ (h.dist_pos hx).ne']
  exact sub_add_cancel _ _
end P21481
