import P21481.TargetSupport
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

omit [FiniteDimensional ℝ E] in
theorem ordered_line_slopes {x : E} (hx : x ≠ 0) {u : E → ℝ}
    {s t a b : ℝ} (hst : s < t)
    (ha : a • x ∈ slopes univ u (s • x)) (hb : b • x ∈ slopes univ u (t • x)) :
    a ≤ b := by
  have h := monotone_slopes (mem_univ _) (mem_univ _) ha hb
  rw [← sub_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  exact (mul_le_mul_iff_left₀ (mul_pos (sub_pos.mpr hst)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)))).mp h

def unitRay (x : E) : Set E := (fun t : ℝ => t • x) '' Icc 0 1

omit [FiniteDimensional ℝ E] in
theorem line_slope_interval (hd : Module.finrank ℝ E = 1) {x : E} (hx : x ≠ 0)
    {u : E → ℝ} (hz : (0:E) ∈ slopes univ u 0)
    (hs : univ ⊆ slopeImage univ u univ)
    {a : ℝ} (ha : a • x ∈ slopes univ u x) :
    0 ≤ a ∧ slopeImage univ u ((unitRay x \ {0}) \ {x}) ⊆ a • unitRay x ∧
      a • unitRay x ⊆ slopeImage univ u (unitRay x) := by
  have h0 : (0:ℝ) • x ∈ slopes univ u ((0:ℝ) • x) := by simpa using hz
  have h1 : a • x ∈ slopes univ u ((1:ℝ) • x) := by simpa using ha
  have hn := ordered_line_slopes hx zero_lt_one h0 h1
  have hall := (finrank_eq_one_iff_of_nonzero' x hx).mp hd
  refine ⟨hn,?_,?_⟩
  · rintro y ⟨_,⟨⟨⟨t,⟨ht,ht'⟩,rfl⟩,hzero⟩,hone⟩,hy⟩
    obtain ⟨b,rfl⟩ := hall y
    have hb := ordered_line_slopes hx (ht.lt_of_ne (by rintro rfl; simp at hzero)) h0 hy
    have hb' := ordered_line_slopes hx (ht'.lt_of_ne (by rintro rfl; simp at hone)) hy h1
    rcases hn.eq_or_lt with rfl | hp
    · rw [le_antisymm hb' hb]
      exact ⟨_,⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩,by simp⟩
    exact ⟨_,⟨b/a,⟨div_nonneg hb hn,(div_le_one hp).mpr hb'⟩,rfl⟩,by
      dsimp only; rw [smul_smul,mul_div_cancel₀ _ hp.ne']⟩
  rintro _ ⟨_,⟨t,⟨ht,ht'⟩,rfl⟩,rfl⟩
  dsimp only; rw [smul_smul]
  have hb := mul_nonneg hn ht
  have hb' := mul_le_of_le_one_right hn ht'
  rcases hb.eq_or_lt with he | hpos
  · rw [← he]
    exact ⟨_,⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩,h0⟩
  rcases hb'.eq_or_lt with he | hlt
  · rw [he]
    exact ⟨_,⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩,h1⟩
  obtain ⟨z,_,hz'⟩ := hs (mem_univ ((a*t) • x))
  obtain ⟨s,rfl⟩ := hall z
  exact ⟨_,⟨s,⟨le_of_not_gt (fun h => hpos.not_ge (ordered_line_slopes hx h hz' h0)),
    le_of_not_gt (fun h => hlt.not_ge (ordered_line_slopes hx h h1 hz'))⟩,rfl⟩,hz'⟩

end P21481
