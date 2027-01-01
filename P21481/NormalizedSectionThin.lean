import P21481.ShortComponentBound
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Pointwise
variable {d : ℕ} [NeZero d] {L : E ≃ₗ[ℝ] E}

theorem axis_le_diameter (p : PrincipalFrame L d) {K : Set E} (hk : Bornology.IsBounded K)
    {a : E} (hi : closedBall a 1 ⊆ L ⁻¹' K) : p.l 0 ≤ diam K := by
  have hx : L (a + p.v 0) ∈ K := hi (by simp [mem_closedBall,dist_eq_norm])
  have hy : L a ∈ K := hi (mem_closedBall_self zero_le_one)
  have h := dist_le_diam_of_mem hk hx hy
  rwa [dist_eq_norm,← map_sub,add_sub_cancel_left,p.forward,norm_smul,p.w.norm_eq_one,
    Real.norm_of_nonneg (p.pos _).le,mul_one] at h

theorem normalized_section_thin (p : PrincipalFrame L d) (k : Fin d)
    {K : Set E} (hk : Bornology.IsBounded K) {a : E} {B : ℝ} (hb : 0 < B)
    (hi : closedBall a 1 ⊆ L ⁻¹' K) (ho : L ⁻¹' K ⊆ closedBall 0 B) :
    ∀ x ∈ (diam K)⁻¹ • K, ‖x - (longPlane p.w k.val).starProjection x‖ ≤ B * (p.l k / p.l 0) := by
  have hl := axis_le_diameter p hk hi
  have hp := (p.pos 0).trans_le hl
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
  obtain ⟨z,rfl⟩ := L.surjective y
  have hz := mem_closedBall_zero_iff.mp (ho (show z ∈ L ⁻¹' K from hy))
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  calc
    _ ≤ (diam K)⁻¹ * (p.l k * B) := mul_le_mul_of_nonneg_left
      ((short_component_bound p k z).trans (mul_le_mul_of_nonneg_left hz (p.pos k).le))
      (inv_pos.mpr hp).le
    _ ≤ (p.l 0)⁻¹ * (p.l k * B) := mul_le_mul_of_nonneg_right
      (by simpa only [one_div] using one_div_le_one_div_of_le (p.pos 0) hl) (mul_pos (p.pos k) hb).le
    _ = _ := by rw [div_eq_mul_inv]; ring

end P21481
