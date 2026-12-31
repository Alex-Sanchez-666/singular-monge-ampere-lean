import P21481.CutoffLemma
open TopologicalSpace MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem strict_polar_slopes {u : E → ℝ} (hn : ∀ z, 0 ≤ u z)
    {v : ℝ} (hv : 0 < v) {K : NonemptyCompacts E} (hk : (K : Set E) = sectionAt univ u v)
    {x y : E} (hx : bodyGain K x 0 < v) (hy : y ∈ slopes univ u x) :
    y ∈ sectionAt univ u v := by
  let a := ⟪y,x⟫ - u x
  have ha (z : E) : ⟪y,z⟫ - u z ≤ a := by
    have h := hy z (mem_univ _)
    rw [inner_sub_right] at h
    unfold a
    linarith
  rcases le_or_gt a v with h|h
  · exact fun z _ => (ha z).trans h
  have hp := hv.trans h
  have ht : 0 ≤ v / a := (div_pos hv hp).le
  have hl := (div_le_one hp).mpr h.le
  have he := div_mul_cancel₀ v hp.ne'
  have hm : (v / a) • y ∈ (K : Set E) := by
    rw [hk]
    intro z _
    rw [real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (ha z) ht, mul_le_mul_of_nonneg_right hl (hn z)]
  have hu : ⟪(v / a) • y,x⟫ - 0 ≤ bodyGain K x 0 :=
    (bodyGain_greatest K x 0).2 ⟨_,hm,rfl⟩
  rw [real_inner_smul_left] at hu
  exact ((hx.not_ge ((he.symm.le.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (hn x)) ht)).trans (by simpa using hu)))).elim

end P21481
