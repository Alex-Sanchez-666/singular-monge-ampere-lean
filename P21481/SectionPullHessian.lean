import P21481.SectionAffineHessian
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_pull_hessian (L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hz : cutChart L (-L x) x = 0)
    (hu : ContDiffAt ℝ 2 (fun y => t * u ((cutChart L (-L x)).symm y)) 0) :
    let U := fun y => t * u ((cutChart L (-L x)).symm y)
    ContDiffAt ℝ 2 u x ∧ ∀ v : E,
      ⟪fderiv ℝ (gradient u) x v,v⟫ =
        t⁻¹ * ⟪fderiv ℝ (gradient U) 0 (L v),L v⟫ := by
  intro U
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  let T := cutChart L (-L x)
  have h0 : A x + -L x = 0 := hz
  have hU : ContDiffAt ℝ 2 U (A x + -L x) := by rw [h0]; exact hu
  have he : (fun y => t⁻¹ * U (A y + -L x)) = u := by
    funext y
    change t⁻¹ * (t * u (T.symm (T y))) = _
    rw [T.symm_apply_apply,inv_mul_cancel_left₀ ht.ne']
  constructor
  · have hA : ContDiffAt ℝ 2 (fun y => A y + -L x) x :=
      A.contDiff.contDiffAt.add contDiffAt_const
    have hcomp := hU.comp x hA
    have hc : ContDiffAt ℝ 2 (fun y => t⁻¹ * U (A y + -L x)) x :=
      contDiffAt_const.mul hcomp
    exact he ▸ hc
  intro v
  have h := section_affine_hessian A (-L x) t⁻¹ hU v
  rw [he,h0] at h
  exact h
end P21481
