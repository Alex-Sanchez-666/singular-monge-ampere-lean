import P21481.AxisCrossDirection
import P21481.AxesOfAdjointBound
import P21481.NestedAdjointBound
import P21481.RestrictedAxes
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

variable [FiniteDimensional ℝ E] {L M : E ≃ₗ[ℝ] E}

theorem nested_axes (p : PrincipalFrame L d) (q : PrincipalFrame M d)
    {K S : Set E} {a b : E} {R : ℝ} (hr : 0 ≤ R)
    (hi : closedBall a 1 ⊆ L ⁻¹' K) (hn : K ⊆ S) (ho : M ⁻¹' S ⊆ closedBall b R)
    (j : Fin d) : p.l j ≤ R * q.l j := by
  obtain ⟨x,hx,hl,hs⟩ := axis_cross_direction p.w q.w j
  refine axes_of_adjoint_bound p q j hx hl hs hr (nested_adjoint_bound (a:=a) (b:=b) hr ?_ x)
  intro y hy
  apply ho
  rw [mem_preimage,M.apply_symm_apply]
  exact hn (hi hy)

end P21481
