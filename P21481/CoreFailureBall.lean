import P21481.SectionRankBound
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem core_failure_ball {u : E → ℝ} (hc : ConvexOn ℝ univ u) (hn : ∀ x, 0 ≤ u x)
    (h0 : u 0 = 0) {z : E} {δ : ℝ} (hd : 0 < δ)
    (hb : closedBall z δ ⊆ sectionAt univ u 2) (hz : z ∉ sectionAt univ u 1) :
    ball z (δ/16) ⊆ slopeImage univ u {x | ‖x‖ ≤ 4/δ ∧ 1/2 < ⟪z,x⟫} := by
  obtain ⟨w,hw⟩ := section_interior_has_rank hc h0 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (closedBall_mem_nhds z hd) hb))
  have hw' := section_rank_bound h0 (by norm_num) hd hb hw
  have hlarge : 1 < ⟪z,w⟫ - u w := by
    by_contra! h
    apply hz
    intro y _
    have hy := hw y (mem_univ _)
    rw [inner_sub_right] at hy
    linarith
  intro y hy
  have hdist : ‖y-z‖ < δ/16 := by simpa only [mem_ball,dist_eq_norm] using hy
  have hb' : closedBall y (δ/2) ⊆ sectionAt univ u 2 := by
    apply Subset.trans _ hb
    intro q hq
    rw [mem_closedBall] at hq ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle q y z]
  obtain ⟨x,hx⟩ := section_interior_has_rank hc h0 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (closedBall_mem_nhds y (half_pos hd)) hb'))
  have hx' : ‖x‖ ≤ 4/δ := by
    refine (section_rank_bound h0 (by norm_num) (half_pos hd) hb' hx).trans_eq ?_
    field_simp; norm_num
  have err (v : E) (hv : ‖v‖ ≤ 4/δ) : ⟪y-z,v⟫ ≤ 1/4 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul hdist.le hv (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp; norm_num
  have h₁ := err x hx'
  have h₂ := err (-w) (by rw [norm_neg]; exact hw'.trans (div_le_div_of_nonneg_right (by norm_num) hd.le))
  have h₃ := hx w (mem_univ _)
  rw [inner_sub_right] at h₃
  rw [inner_neg_right] at h₂
  rw [inner_sub_left] at h₁ h₂
  exact ⟨x,⟨hx',by linarith [hn x]⟩,hx⟩

end P21481
