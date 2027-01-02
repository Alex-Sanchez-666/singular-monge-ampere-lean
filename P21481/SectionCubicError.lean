import P21481.SchauderPotentialHessian
import P21481.LocalHessian
import P21481.HessianTangentError
import P21481.SectionQuadraticControl
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_cubic_error {B q : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hu : ∀ y ∈ closedBall (0:E) q, ContDiffAt ℝ 2 u y)
    (hh : ∀ y ∈ closedBall (0:E) q,
      ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) 0‖ ≤ B*q)
    (x : E) (hx : ‖x‖ = q) :
    |u x - u 0 - ⟪gradient u 0,x⟫ - ⟪fderiv ℝ (gradient u) 0 x,x⟫/2| ≤ B*q^3 := by
  let P := fderiv ℝ (gradient u) 0
  have h0 : (0:E) ∈ closedBall (0:E) q := mem_closedBall_self hq.le
  have hs : ∀ v w, ⟪P v,w⟫ = ⟪v,P w⟫ := local_hessian_symm (hu 0 h0)
  let F := fun y => u y - schQuad (1/2) P y
  have hd (y : E) (hy : y ∈ closedBall (0:E) q) :
      HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient u y - P y)) y := by
    have ht := ((hu y hy).differentiableAt (by norm_num)).hasFDerivAt.sub
      (schQuad_fderiv (1/2) hs y)
    rw [map_sub,toDual_gradient]
    norm_num at ht
    exact ht
  have hg (y : E) (hy : y ∈ closedBall (0:E) q) :
      ‖fderiv ℝ F y - fderiv ℝ F 0‖ ≤ B*q*q := by
    rw [(hd y hy).fderiv,(hd 0 h0).fderiv,← map_sub,LinearIsometryEquiv.norm_map,
      map_zero,sub_zero,sub_right_comm]
    have h := (convex_closedBall (0:E) q).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (gradient_c_one (hu z hz)).differentiableAt one_ne_zero) hh h0 hy
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by positivity))
  have hx' := mem_closedBall_zero_iff.mpr hx.le
  have h := (convex_closedBall (0:E) q).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hd z hz).differentiableAt) hg h0 hx'
  rw [(hd 0 h0).fderiv,map_zero,sub_zero,sub_zero,Real.norm_eq_abs,hx] at h
  change |F x - F 0 - ⟪gradient u 0,x⟫| ≤ _ at h
  simp only [F,schQuad,map_zero,inner_zero_left,mul_zero,sub_zero,P] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith
end P21481
