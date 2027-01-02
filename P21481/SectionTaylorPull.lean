import P21481.SectionScaledLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_taylor_pull (L : E ≃ₗ[ℝ] E) {t q B : ℝ} (ht : 0 < t)
    (hz : cutChart L (-L x) x = 0) (hq : 0 < q) (hB : 0 ≤ B)
    (hu : SectionHessianControl (fun y => t * u ((cutChart L (-L x)).symm y)) B q)
    (v : E) (hv : ‖L v‖ = q) :
    |u (x+v) - u x - ⟪gradient u x,v⟫ - ⟪fderiv ℝ (gradient u) x v,v⟫/2| ≤
      t⁻¹ * (B*q^3) := by
  let T := cutChart L (-L x)
  let U := fun y => t * u (T.symm y)
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ContDiffAt ℝ 2 U 0 := hu.1 0 (mem_closedBall_self hq.le)
  have hs := (section_pull_hessian L (u:=u) ht hz hc).2 v
  have h0 : A x + -L x = 0 := hz
  have hU : ContDiffAt ℝ 2 U (A x + -L x) := by rw [h0]; exact hc
  have he : (fun y => t⁻¹ * U (A y + -L x)) = u := by
    funext y
    change t⁻¹ * (t * u (T.symm (T y))) = _
    rw [T.symm_apply_apply,inv_mul_cancel_left₀ ht.ne']
  have hg := section_affine_gradient A (-L x) t⁻¹ (hU.differentiableAt (by norm_num))
  rw [he,h0] at hg
  have ha : u (x+v) = t⁻¹ * U (L v) := by
    have h1 := congrFun he (x+v)
    rw [map_add,add_right_comm,h0,zero_add] at h1
    exact h1.symm
  have hb : u x = t⁻¹ * U 0 := by
    have h1 := congrFun he x
    rwa [h0,eq_comm] at h1
  have h := section_cubic_error (u:=U) hq hB hu.1 hu.2 (L v) hv
  rw [hg,hs,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,ha,hb]
  change |t⁻¹ * U (L v) - t⁻¹ * U 0 - t⁻¹ * ⟪gradient U 0,L v⟫ -
    t⁻¹ * ⟪fderiv ℝ (gradient U) 0 (L v),L v⟫ / 2| ≤ _
  rw [mul_div_assoc,← mul_sub,← mul_sub,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le
end P21481
