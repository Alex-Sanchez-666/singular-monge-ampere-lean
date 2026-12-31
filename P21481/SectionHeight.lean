import P21481.Sections
import Mathlib.Topology.MetricSpace.Closeds
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {D : Set E} {v w R : ℝ}

theorem section_height_contract (hu : ∀ z ∈ D, 0 ≤ u z) (hv : 0 < v) (hw : v ≤ w)
    {y : E} (hy : y ∈ sectionAt D u w) : (v/w) • y ∈ sectionAt D u v := by
  have h := hv.trans_le hw
  intro x hx
  rw [real_inner_smul_left,div_mul_eq_mul_div,div_sub' h.ne',div_le_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_left (hy _ hx) hv.le,
    mul_le_mul_of_nonneg_right hw (hu _ hx)]

theorem section_height_bound (hu : ∀ z ∈ D, 0 ≤ u z)
    (hb : sectionAt D u 1 ⊆ closedBall (0:E) R) (hw : 0 < w) :
    sectionAt D u w ⊆ closedBall (0:E) (max 1 w * R) := by
  intro y hy
  rcases le_total w 1 with h|h
  · rw [max_eq_left h,one_mul]
    exact hb (sectionAt_mono h hy)
  rw [max_eq_right h,mem_closedBall_zero_iff]
  have hh := mem_closedBall_zero_iff.mp (hb (section_height_contract hu one_pos h hy))
  rwa [one_div,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_le_iff₀ hw] at hh

theorem section_height_distance (hu : ∀ z ∈ D, 0 ≤ u z)
    (hb : sectionAt D u 1 ⊆ closedBall (0:E) R) (hr : 0 ≤ R)
    (hv : 0 < v) (hw : v ≤ w) :
    hausdorffDist (sectionAt D u v) (sectionAt D u w) ≤
      (1-v/w) * (max 1 w * R) := by
  have h := hv.trans_le hw
  have hn := sub_nonneg.mpr ((div_le_one h).mpr hw)
  have hp : 0 ≤ (1-v/w) * (max 1 w * R) := by positivity
  apply hausdorffDist_le_of_mem_dist hp
  · exact fun x hx => ⟨x,sectionAt_mono hw hx,by rwa [dist_self]⟩
  intro y hy
  refine ⟨_,section_height_contract hu hv hw hy,?_⟩
  rw [dist_eq_norm,show y - (v/w) • y = (1-v/w) • y by rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp (section_height_bound hu hb h hy)) hn
end P21481
