import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem axis_outer_diameter [NeZero d] (p : PrincipalFrame L d) {K : Set E}
    {B : ℝ} (hb : 0 < B) (ho : L ⁻¹' K ⊆ closedBall 0 B) :
    diam K ≤ 2*B*p.l 0 := by
  have hp := p.pos 0
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨z,rfl⟩ := L.surjective x
  obtain ⟨u,rfl⟩ := L.surjective y
  have hz := mem_closedBall_zero_iff.mp (ho (show z ∈ L ⁻¹' K from hx))
  have hu := mem_closedBall_zero_iff.mp (ho (show u ∈ L ⁻¹' K from hy))
  rw [dist_eq_norm,← map_sub,mul_comm (2*B)]
  exact (axis_norm_le (A:=L.toLinearMap) (v:=p.v) (w:=p.w) (l:=p.l) p.forward hp.le
    (fun i => by rw [abs_of_pos (p.pos i)]; exact p.order (Fin.zero_le i)) (z-u)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le z u).trans (by linarith)) hp.le)

end P21481
