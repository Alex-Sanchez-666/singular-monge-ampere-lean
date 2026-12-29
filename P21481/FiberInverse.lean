import P21481.MassGeometry
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fiber_inverse {D : Set E} {u : E → ℝ} {a w y : E} {v : ℝ}
    (hk : IsCompact D) (hD : (0:E) ∈ D) (hu : ContinuousOn u D)
    (hv : 1 ≤ v) (hi : closedBall a 1 ⊆ sectionAt D u 1)
    (hw : a+w ∈ sectionAt D u v) (hy : y ∉ sectionAt D u 2)
    (hd : ‖y-(a+(1/2:ℝ) • w)‖ < 1/(16*v)) :
    ∃ x : E, y ∈ slopes D u x ∧ ‖x‖ < 5*v ∧ 1 < ⟪w,x⟫ := by
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨0,hD⟩
    (hu.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun z => u z - ⟪y,z⟫) D)
  have hmax : 2 < ⟪y,x⟫ - u x := by
    by_contra! h
    apply hy
    intro z hz
    have hh : u x - ⟪y,x⟫ ≤ u z - ⟪y,z⟫ := hmin hz
    linarith
  have hv0 := zero_lt_one.trans_le hv
  let z := y-(a+(1/2:ℝ) • w)
  have hh : ⟪y,x⟫ = ⟪a,x⟫ + (1/2)*⟪w,x⟫ + ⟪z,x⟫ := by
    unfold z
    rw [inner_sub_left,inner_add_left,real_inner_smul_left]
    ring
  have hz : ⟪z,x⟫ ≤ 1/(16*v)*‖x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
  have ha := hi (mem_closedBall_self zero_le_one) x hx
  have hb := hw x hx
  rw [inner_add_left] at hb
  have hnorm : ‖x‖ < 5*v := by
    by_cases h0 : x = 0
    · rw [h0,norm_zero]; positivity
    have hx0 := norm_pos_iff.mpr h0
    have hm : a + ‖x‖⁻¹ • x ∈ closedBall a 1 := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hx0).le,inv_mul_cancel₀ hx0.ne']
    have hs := hi hm x hx
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      pow_two,← mul_assoc,inv_mul_cancel₀ hx0.ne',one_mul] at hs
    have hz' : ⟪z,x⟫ ≤ 1/4*‖x‖ := hz.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity : 0 < 16*v)).mpr (by linarith)) hx0.le)
    linarith
  refine ⟨x,?_,hnorm,?_⟩
  · intro p hp
    have h : u x - ⟪y,x⟫ ≤ u p - ⟪y,p⟫ := hmin hp
    rw [inner_sub_right]
    linarith
  have he := hz.trans_lt (mul_lt_mul_of_pos_left hnorm (by positivity))
  rw [show 1/(16*v)*(5*v) = 5/16 by field_simp] at he
  linarith
end P21481
