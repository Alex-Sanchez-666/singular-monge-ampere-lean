import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem short_component_bound (p : PrincipalFrame L d) (k : Fin d) (x : E) :
    ‖L x - (longPlane p.w k.val).starProjection (L x)‖ ≤ p.l k * ‖x‖ := by
  let S := shortSpace p.w k.val
  let z := S.starProjection (L x)
  rw [longPlane,Submodule.starProjection_orthogonal_val,sub_sub_cancel]
  change ‖z‖ ≤ _
  by_cases h : z = 0
  · rw [h,norm_zero]; exact mul_nonneg (p.pos k).le (norm_nonneg _)
  have hu : ‖LinearMap.adjoint L.toLinearMap z‖ ≤ p.l k * ‖z‖ := by
    apply axis_restricted_le (v:=p.w) (w:=p.v) (l:=p.l) p.backward (p.pos k).le
    intro i
    rcases lt_or_ge i k with hi|hi
    · exact Or.inl (S.starProjection_apply_mem (L x) i hi)
    exact Or.inr (by rw [abs_of_pos (p.pos i)]; exact p.order hi)
  have he := S.starProjection_inner_eq_zero (L x) z (S.starProjection_apply_mem (L x))
  change ⟪L x - z,z⟫ = 0 at he
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at he
  have hb := (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg x))
  rw [LinearMap.adjoint_inner_right] at hb
  change ⟪L x,z⟫ ≤ _ at hb
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  linarith

end P21481
