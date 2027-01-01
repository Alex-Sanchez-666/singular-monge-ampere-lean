import P21481.PlaneSectionProfile
import P21481.PlaneAxialSection
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_section_clip (hn : ∀ z, 0 ≤ f z) {x y : E} (hy : y ∈ slopes univ f x)
    {t : ℝ} (ht : 0 < t) :
    (max 1 ((⟪y,x⟫ - f x)/t))⁻¹ • y ∈ sectionAt univ f t := by
  let m := max 1 ((⟪y,x⟫ - f x)/t)
  have hm : 1 ≤ m := le_max_left _ _
  have hp := zero_lt_one.trans_le hm
  intro z hz
  have h := hy z hz
  rw [inner_sub_right] at h
  rw [real_inner_smul_left,sub_le_iff_le_add,inv_mul_le_iff₀ hp]
  have hh : ⟪y,x⟫ - f x ≤ m*t := (div_le_iff₀ ht).mp (le_max_right _ _)
  linarith [le_mul_of_one_le_left (hn z) hm]
end P21481
