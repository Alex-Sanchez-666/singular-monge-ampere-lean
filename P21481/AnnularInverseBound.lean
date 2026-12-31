import P21481.AnnularNormalization
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine map carrying the unit ball into the radius-two ball has
linear part of norm at most four, by testing half-unit vectors. -/
theorem annular_inverse_bound (L : E ≃ₗ[ℝ] E) (x : E)
    (h : ∀ u ∈ ball (0:E) 1, ‖x + L.symm u‖ < 2) (v : E) :
    ‖L.symm v‖ ≤ 4 * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let t := (2 * ‖v‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hu : t • v ∈ ball (0:E) 1 := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.le]
    unfold t
    field_simp
    norm_num
  have h1 := h _ hu
  have h0 := h (-(t • v)) (by rw [mem_ball_zero_iff,norm_neg]; exact mem_ball_zero_iff.mp hu)
  have hm := norm_sub_le (x + L.symm (t • v)) (x + L.symm (-(t • v)))
  rw [add_sub_add_left_eq_sub,map_neg,sub_neg_eq_add,← two_smul ℝ,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),map_smul,norm_smul,
    Real.norm_of_nonneg ht.le] at hm
  rw [map_smul] at h1
  rw [map_neg,map_smul] at h0
  have hb : t * ‖L.symm v‖ ≤ 2 := by linarith
  unfold t at hb
  field_simp at hb
  linarith [norm_nonneg (L.symm v)]

end P21481
