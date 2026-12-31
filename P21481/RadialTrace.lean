import P21481.RadialProjectionActions
import P21481.TangentInverseUpdate
import P21481.RadialTraceCoefficient
import P21481.JointRadialLaw
import Mathlib.LinearAlgebra.Trace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Algebraic step of the trace identity. A and C are the two Hessians,
B and L their inverses, H the support Hessian and J the derivative of y/ρ. -/
theorem radial_trace (A B C L H J : E →ₗ[ℝ] E) (θ Y : E) {h ρ r b m n : ℝ} {d : ℕ}
    (hh : 0 < h) (hp : 0 < ρ) (hb : 0 < b) (hy : ⟪θ,Y⟫ = h)
    (hr : r = (d+1:ℝ) * ρ^d / h)
    (hj : ∀ v, J v = ρ⁻¹ • (v - (⟪θ,v⟫ / h) • Y))
    (hs : H.IsSymmetric) (ht : H θ = 0)
    (hab : ∀ v, A (B v) = v) (hl : ∀ v, L (C v) = v)
    (hi : ∀ v, B v = (ρ/r) • (H v + (n * ⟪Y,v⟫) • Y))
    (hc : ∀ v, C v = (b / (d+1:ℝ) * ρ ^ (b - (d+1:ℝ))) •
      (A v + (m * ⟪r • θ,v⟫) • (r • θ))) :
    LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) =
      h / (b * ρ^b) * LinearMap.trace ℝ E H := by
  obtain ⟨hy0,hθ,hjH,hHj⟩ := radial_projection_actions J H θ Y hh hy hj hs ht
  have hB (z : E) : B (LinearMap.adjoint J z) = r⁻¹ • H z := by
    rw [hi,LinearMap.adjoint_inner_right,hy0,inner_zero_left,hHj]
    simp only [mul_zero,zero_smul,add_zero,smul_smul]
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul]
  have he : J.comp (L.comp (LinearMap.adjoint J)) = (h / (b * ρ^b)) • H := by
    ext z
    have hz : ⟪r • θ,B (LinearMap.adjoint J z)⟫ = 0 := by
      rw [hB,real_inner_smul_left,real_inner_smul_right,hθ,mul_zero,mul_zero]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      tangent_inverse_update A B C L (r • θ) (by positivity) hab hl hc _ hz,
      hB,map_smul,map_smul,hjH,smul_smul,smul_smul,radial_trace_coefficient hp hb hh hr]
    rfl
  rw [he,map_smul,smul_eq_mul]

end P21481
