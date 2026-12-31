import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bodyGain_of_contact (K : NonemptyCompacts E) {θ Y : E}
    (hy : Y ∈ (K : Set E)) (hm : ∀ z ∈ (K:Set E), ⟪θ,z⟫ ≤ ⟪θ,Y⟫) :
    bodyGain K θ 0 = ⟪θ,Y⟫ ∧ Y ∈ slopes univ (fun x => bodyGain K x 0) θ := by
  have h (x : E) : ⟪Y,x⟫ ≤ bodyGain K x 0 := by
    simpa using (bodyGain_greatest K x 0).2 ⟨Y,hy,rfl⟩
  have he : bodyGain K θ 0 = ⟪θ,Y⟫ := by
    apply le_antisymm
    · obtain ⟨z,hz,hz'⟩ := (bodyGain_greatest K θ 0).1
      dsimp only at hz'
      rw [← hz',sub_zero,real_inner_comm]
      exact hm _ hz
    · rw [real_inner_comm]
      exact h θ
  refine ⟨he,fun x _ => ?_⟩
  dsimp only
  rw [he,real_inner_comm Y θ,inner_sub_right]
  linarith [h x]

end P21481
