import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A level whose support is smaller than its height cuts off every
larger candidate in the conjugate formula. -/
theorem slope_height_bounded {u : E → ℝ} (hn : ∀ z, 0 ≤ u z) (h0 : u 0 = 0)
    {x y : E} (hy : y ∈ slopes univ u x) {M : ℝ} (hp : 0 < M)
    (hc : ∀ z ∈ sectionAt univ u M, ⟪z,x⟫ < M) :
    ∃ v ∈ Icc 0 M, y ∈ sectionAt univ u v ∧ u x = ⟪y,x⟫ - v := by
  let v := ⟪y,x⟫ - u x
  have hm : y ∈ sectionAt univ u v := by
    intro z hz
    have h := hy z hz
    rw [inner_sub_right] at h
    unfold v
    linarith
  have hv : 0 ≤ v := by simpa [h0] using hm 0 (mem_univ _)
  refine ⟨v,⟨hv,?_⟩,hm,by unfold v; ring⟩
  by_contra! h
  have hv' := hp.trans h
  have hs : (M/v) • y ∈ sectionAt univ u M := by
    intro z hz
    rw [real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (hm z hz) (div_pos hp hv').le,
      mul_le_mul_of_nonneg_right ((div_le_one hv').mpr h.le) (hn z),div_mul_cancel₀ M hv'.ne']
  have he := hc _ hs
  rw [real_inner_smul_left,div_mul_eq_mul_div,div_lt_iff₀ hv'] at he
  exact he.not_ge (mul_le_mul_of_nonneg_left (sub_le_self _ (hn x)) hp.le)

end P21481
