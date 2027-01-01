import P21481.LongProjectionBound
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℕ} {L M : E ≃ₗ[ℝ] E}

theorem plane_cross_estimate (p : PrincipalFrame L d) (r : PrincipalFrame M d)
    (k : Fin d) {K S : Set E} {a b : E} {R m : ℝ} (hr : 0 < R)
    (hi : closedBall a 1 ⊆ L ⁻¹' K) (hn : K ⊆ S) (ho : M ⁻¹' S ⊆ closedBall b R)
    (hm : 0 < m) (hl : ∀ i < k, m ≤ p.l i) :
    ∀ x ∈ (longPlane r.w k.val)ᗮ,
      ‖(longPlane p.w k.val).starProjection x‖ ≤ R * r.l k / m * ‖x‖ := by
  intro x hx
  rw [longPlane,Submodule.orthogonal_orthogonal] at hx
  have hu : ‖LinearMap.adjoint M.toLinearMap x‖ ≤ r.l k * ‖x‖ := by
    apply axis_restricted_le (v:=r.w) (w:=r.v) (l:=r.l) r.backward (r.pos k).le
    intro i
    rcases lt_or_ge i k with h|h
    · exact Or.inl (hx i h)
    exact Or.inr (by rw [abs_of_pos (r.pos i)]; exact r.order h)
  have hb := nested_adjoint_bound (L:=L) (M:=M) (a:=a) (b:=b) hr.le (by
    intro y hy
    apply ho
    rw [mem_preimage,M.apply_symm_apply]
    exact hn (hi hy)) x
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm _ m,mul_assoc R]
  exact (long_projection_bound p k hm hl x).trans
    (hb.trans (mul_le_mul_of_nonneg_left hu hr.le))

end P21481
