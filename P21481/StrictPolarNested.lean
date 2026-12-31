import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import P21481.LimitSupportMono
import P21481.NestedLimitSections
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem strict_polar_nested {u : E → ℝ} (hn : ∀ z, 0 ≤ u z) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) {K L : NonemptyCompacts E}
    (hk : (K : Set E) = sectionAt univ u s) (hl : (L : Set E) = sectionAt univ u t) :
    {x | bodyGain K x 0 < s} ⊆ {x | bodyGain L x 0 < t} := by
  intro x hx
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest L x 0).1
  rw [hl] at hy
  have ht := hs.trans_le hst
  have hp := div_pos hs ht
  have heq := div_mul_cancel₀ s ht.ne'
  have hmem : (s/t) • y ∈ (K : Set E) := by
    rw [hk]
    intro z hz
    rw [real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (hy z hz) hp.le,
      mul_le_mul_of_nonneg_right ((div_le_one ht).mpr hst) (hn z)]
  have hi : ⟪(s/t) • y,x⟫ - 0 ≤ bodyGain K x 0 :=
    (bodyGain_greatest K x 0).2 ⟨_,hmem,rfl⟩
  change ⟪y,x⟫ - 0 = _ at he
  change bodyGain K x 0 < s at hx
  change bodyGain L x 0 < t
  rw [real_inner_smul_left,sub_zero] at hi
  rw [← he,sub_zero]
  exact lt_of_mul_lt_mul_left ((hi.trans_lt hx).trans_eq heq.symm) hp.le

end P21481
