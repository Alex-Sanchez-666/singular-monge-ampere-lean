import P21481.PrincipalFrame
import P21481.AxisNorm
import P21481.PairedCoordinates
open Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem view_coordinates (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d)
    {t : ℝ} (ht : 0 < t) :
    ∃ T B : E ≃ₗ[ℝ] E, (∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫) ∧
      (∀ x, B (T x) = (t / p.l 0) • x) ∧
      (∀ x, B x = (p.l 0)⁻¹ • LinearMap.adjoint L.toLinearMap x) ∧
      ‖B.toContinuousLinearEquiv.toContinuousLinearMap‖ = 1 := by
  obtain ⟨T,B,h1,h2,h3⟩ := paired_coordinates L ht (p.pos 0)
  refine ⟨T,B,h1,h2,h3,?_⟩
  let F := B.toContinuousLinearEquiv.toContinuousLinearMap
  have h (i : Fin d) : B.toLinearMap (p.w i) = (p.l i / p.l 0) • p.v i := by
    change B (p.w i) = _
    rw [h3,p.backward,smul_smul,div_eq_inv_mul]
  apply le_antisymm
  · refine F.opNorm_le_bound zero_le_one (axis_norm_le h zero_le_one ?_)
    intro i
    rw [abs_of_pos (div_pos (p.pos i) (p.pos 0)),div_le_one (p.pos 0)]
    exact p.order (Fin.zero_le i)
  have hh := F.le_opNorm (p.w 0)
  change ‖B.toLinearMap (p.w 0)‖ ≤ ‖F‖ * ‖p.w 0‖ at hh
  rw [h,div_self (p.pos 0).ne',one_smul,p.v.orthonormal.1,p.w.orthonormal.1,mul_one] at hh
  exact hh
end P21481
