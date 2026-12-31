import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The derivative of radial projection kills the contact direction and
acts by reciprocal radius on the image of the support Hessian. -/
theorem radial_projection_actions (J H : E →ₗ[ℝ] E) (θ Y : E) {h ρ : ℝ}
    (hh : 0 < h) (hy : ⟪θ,Y⟫ = h)
    (hj : ∀ v, J v = ρ⁻¹ • (v - (⟪θ,v⟫ / h) • Y))
    (hs : H.IsSymmetric) (ht : H θ = 0) :
    J Y = 0 ∧ (∀ v, ⟪θ,H v⟫ = 0) ∧
    (∀ v, J (H v) = ρ⁻¹ • H v) ∧
    (∀ v, H (LinearMap.adjoint J v) = ρ⁻¹ • H v) := by
  have hz (v : E) : ⟪θ,H v⟫ = 0 := by rw [← hs θ v,ht,inner_zero_left]
  have hm (v : E) : J (H v) = ρ⁻¹ • H v := by simp [hj,hz]
  refine ⟨by simp [hj,hy,div_self hh.ne'],hz,hm,?_⟩
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [← hs u,LinearMap.adjoint_inner_right,hm,real_inner_smul_left,
    real_inner_smul_right,hs u]

end P21481
