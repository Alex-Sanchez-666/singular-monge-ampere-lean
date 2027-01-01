import P21481.PlaneCrossEstimate
import P21481.ProjectionGapBound
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Pointwise
variable {d : ℕ} [NeZero d] {L M : E ≃ₗ[ℝ] E}

theorem section_plane_rotation (p : PrincipalFrame L d) (r : PrincipalFrame M d)
    (k : Fin d) {u : E → ℝ} (hn : ∀ x, 0 ≤ u x)
    {s t H B c : ℝ} (hh : 1 ≤ H) (hb : 0 < B) (hc : 0 < c) (ht : t ∈ Icc s (H*s))
    {a b : E}
    (hi : closedBall a 1 ⊆ L ⁻¹' sectionAt univ u s)
    (ho : L ⁻¹' sectionAt univ u s ⊆ closedBall 0 B)
    (hi' : closedBall b 1 ⊆ M ⁻¹' sectionAt univ u t)
    (ho' : M ⁻¹' sectionAt univ u t ⊆ closedBall 0 B)
    (hl : ∀ i < k, c * p.l 0 ≤ p.l i) :
    dist (longPlane p.w k.val).starProjection (longPlane r.w k.val).starProjection ≤
      (2*H*B^2/c) * (p.l k / p.l 0) := by
  have hp := zero_lt_one.trans_le hh
  have hsub : sectionAt univ u t ⊆ H • sectionAt univ u s :=
    (sectionAt_mono ht.2).trans (sectionAt_subset_smul (fun x _ => hn x) hh)
  have houter : L ⁻¹' (H • sectionAt univ u s) ⊆ closedBall 0 (H*B) := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_smul_set.mp (show L y ∈ H • sectionAt univ u s from hy)
    have hz' := mem_closedBall_zero_iff.mp (ho (show L.symm z ∈ L ⁻¹' sectionAt univ u s by
      rw [mem_preimage,L.apply_symm_apply]; exact hz))
    have he : y = H • L.symm z := by rw [← map_smul,hzy,L.symm_apply_apply]
    rw [mem_closedBall_zero_iff,he,norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left hz' hp.le
  have hk := nested_axes r p (mul_pos hp hb).le hi' hsub houter k
  have hl' (i) (h : i < k) : c * p.l 0 / B ≤ r.l i := by
    rw [div_le_iff₀ hb,mul_comm (r.l i)]
    exact (hl i h).trans (nested_axes p r hb.le hi (sectionAt_mono ht.1) ho' i)
  have hm := mul_pos hc (p.pos 0)
  have h1 := plane_cross_estimate p r k hb hi (sectionAt_mono ht.1) ho' hm hl
  have h2 := plane_cross_estimate r p k (mul_pos hp hb) hi' hsub houter (div_pos hm hb) hl'
  rw [dist_eq_norm]
  refine (projection_gap_bound _ _ (div_pos (mul_pos hb (r.pos k)) hm).le
    (div_pos (mul_pos (mul_pos hp hb) (p.pos k)) (div_pos hm hb)).le h1 h2).trans ?_
  have h0 := p.pos 0
  refine (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hb.le)
    hm.le) le_rfl).trans ?_
  apply le_of_eq
  field_simp
  ring

end P21481
