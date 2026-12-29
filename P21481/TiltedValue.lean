import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tiltedValue (u : E → ℝ) (c x : E) : ℝ := 1 + u x - ⟪c,x⟫

theorem tilted_norm {u : E → ℝ} {D : Set E} {c : E}
    (hi : closedBall c 1 ⊆ sectionAt D u 1) (x : E) (hx : x ∈ D) :
    ‖x‖ ≤ tiltedValue u c x := by
  have h : c + ‖x‖⁻¹ • x ∈ closedBall c 1 := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    by_cases hz : x = 0
    · simp [hz]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have ht := hi h x hx
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at ht
  have he : ‖x‖⁻¹ * ‖x‖^2 = ‖x‖ := by
    by_cases hz : x = 0
    · simp [hz]
    rw [pow_two,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
  unfold tiltedValue
  linarith

theorem tilted_witness {u : E → ℝ} {D : Set E} {c e : E} {b r : ℝ}
    (he : ‖e‖ = 1) (hc : ‖c‖ ≤ r) (hb : 3*r < b)
    (hn : ∀ z ∈ D, 0 ≤ u z) (ho : sectionAt D u 1 ⊆ closedBall c r) :
    ∃ x ∈ D, tiltedValue u c x < b*⟪e,x⟫ - 1 := by
  by_contra! H
  have hmem : c + b • e ∈ sectionAt D u (2*1) := by
    intro z hz
    rw [inner_add_left,real_inner_smul_left]
    have h := H z hz
    unfold tiltedValue at h
    linarith
  obtain ⟨y,hy,hyc⟩ := mem_smul_set.mp
    (sectionAt_subset_smul hn (by norm_num : (1:ℝ) ≤ 2) hmem)
  have hh : ‖y-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using ho hy
  have heq : b • e = (2:ℝ) • (y-c) + c := by rw [smul_sub,hyc,two_smul]; abel
  have ht := norm_add_le ((2:ℝ) • (y-c)) c
  rw [← heq,norm_smul,he,mul_one,Real.norm_eq_abs,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
  linarith [le_abs_self b]
end P21481
