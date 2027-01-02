import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

theorem section_radial_gap (hr : 0 < r) (hc : ConvexOn ℝ D u) (hx : x ∈ D)
    (hp : p ∈ slopes D u x) {δ : ℝ}
    (hs : ∀ w ∈ sphere x r, δ ≤ u w - u x - ⟪p,w-x⟫)
    {y : E} (hy : y ∈ D) (hd : r ≤ dist y x) : δ ≤ u y - u x - ⟪p,y-x⟫ := by
  let t := r / dist y x
  have hpos := hr.trans_le hd
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one hpos).mpr hd
  let w := (1-t) • x + t • y
  have hw : w-x = t • (y-x) := by unfold w; module
  have hwr : w ∈ sphere x r := by
    rw [mem_sphere,dist_eq_norm,hw,norm_smul,Real.norm_of_nonneg ht,← dist_eq_norm]
    exact div_mul_cancel₀ _ hpos.ne'
  have h := hs w hwr
  rw [hw,real_inner_smul_right] at h
  have he : u w ≤ (1-t)*u x + t*u y := hc.2 hx hy (sub_nonneg.mpr ht') ht (by ring)
  have hn : 0 ≤ u y - u x - ⟪p,y-x⟫ := by linarith [hp y hy]
  linarith [mul_le_mul_of_nonneg_right ht' hn]
end P21481
