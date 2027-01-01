import P21481.NestedAxes
import P21481.Sections
open Set Metric
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {d : ℕ} [NeZero d] {L M : E ≃ₗ[ℝ] E}

theorem section_axis_between (p : PrincipalFrame L d) (r : PrincipalFrame M d)
    (k : Fin d) {u : E → ℝ} (hn : ∀ x, 0 ≤ u x)
    {s t H B : ℝ} (hh : 1 ≤ H) (hb : 0 < B) (ht : t ∈ Icc s (H*s))
    {a b : E}
    (hi : closedBall a 1 ⊆ L ⁻¹' sectionAt univ u s)
    (ho : L ⁻¹' sectionAt univ u s ⊆ closedBall 0 B)
    (hi' : closedBall b 1 ⊆ M ⁻¹' sectionAt univ u t)
    (ho' : M ⁻¹' sectionAt univ u t ⊆ closedBall 0 B) :
    r.l k / r.l 0 ≤ (H*B*B) * (p.l k / p.l 0) := by
  have h0 := nested_axes p r hb.le hi (sectionAt_mono ht.1) ho' 0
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
  rw [← mul_div_assoc,div_le_div_iff₀ (r.pos 0) (p.pos 0)]
  calc
    _ ≤ (H*B*p.l k) * (B*r.l 0) := mul_le_mul hk h0 (p.pos 0).le
      (mul_pos (mul_pos hp hb) (p.pos k)).le
    _ = _ := by ring

end P21481
