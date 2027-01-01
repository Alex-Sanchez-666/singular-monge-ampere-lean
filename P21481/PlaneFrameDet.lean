import P21481.PrincipalAxes
import P21481.TwoUpdates
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem plane_frame_det (hd : Module.finrank ℝ E = 2) {e w : E}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪e,w⟫ = 0)
    (A : E →L[ℝ] E) (hs : A.toLinearMap.IsSymmetric) :
    A.det = ⟪A e,e⟫ * ⟪A w,w⟫ - ⟪A e,w⟫^2 := by
  classical
  have hon : Orthonormal ℝ (![e,w] : Fin 2 → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [he,hw,ho,show ⟪w,e⟫ = 0 by rwa [real_inner_comm]]
  have hspan := hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hd])
  let v := OrthonormalBasis.mk hon hspan.ge
  have hv : ⇑v = ![e,w] := OrthonormalBasis.coe_mk _ _
  have h (i j : Fin 2) : LinearMap.toMatrix v.toBasis v.toBasis A.toLinearMap i j =
      ⟪v i,A (v j)⟫ := by
    rw [LinearMap.toMatrix_apply,v.coe_toBasis_repr_apply,v.repr_apply_apply]
    rfl
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix v.toBasis,Matrix.det_fin_two,h,h,h,h,hv]
  change ⟪e,A e⟫ * ⟪w,A w⟫ - ⟪e,A w⟫ * ⟪w,A e⟫ = _
  rw [real_inner_comm e (A e),real_inner_comm w (A w),real_inner_comm w (A e),
    show ⟪e,A w⟫ = ⟪A e,w⟫ from (hs e w).symm,pow_two,real_inner_comm w (A e)]

end
end P21481
