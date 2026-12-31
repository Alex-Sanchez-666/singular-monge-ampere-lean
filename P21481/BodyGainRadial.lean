import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bodyGain_radial (K : NonemptyCompacts E) (θ : E) {r : ℝ} (hr : 0 ≤ r) (v : ℝ) :
    bodyGain K (r • θ) v = r * bodyGain K θ 0 - v := by
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest K (r • θ) v).1
  obtain ⟨z,hz,hf⟩ := (bodyGain_greatest K θ 0).1
  have h₁ : ⟪y,θ⟫ - 0 ≤ bodyGain K θ 0 := (bodyGain_greatest K θ 0).2 ⟨y,hy,rfl⟩
  have h₂ : ⟪z,r • θ⟫ - v ≤ bodyGain K (r • θ) v :=
    (bodyGain_greatest K (r • θ) v).2 ⟨z,hz,rfl⟩
  change ⟪y,r • θ⟫ - v = _ at he
  change ⟪z,θ⟫ - 0 = _ at hf
  rw [real_inner_smul_right] at he h₂
  rw [sub_zero] at h₁ hf
  exact le_antisymm (by rw [← he]; exact sub_le_sub (mul_le_mul_of_nonneg_left h₁ hr) le_rfl)
    (by rw [← hf]; exact h₂)

end P21481
