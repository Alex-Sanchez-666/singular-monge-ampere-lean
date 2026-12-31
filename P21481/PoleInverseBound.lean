import P21481.PoleMap
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

omit [FiniteDimensional ℝ E] in
theorem pole_inverse_bound (T : E ≃ₗ[ℝ] E) {u x y : E} {a : ℝ} (hu : ‖u‖ = 1)
    (hx : ‖x‖ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1) (ht : ‖T u‖ ≤ a * ‖T x‖)
    (he : y = a • x + (1-a) • (⟪u,x⟫ • u)) : ‖T y‖ ≤ 2*a*‖T x‖ := by
  have hi : |⟪u,x⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [hu,one_mul]; exact hx)
  rw [he,map_add,map_smul,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (sub_nonneg.mpr ha'),Real.norm_eq_abs]
  have h₁ := mul_le_of_le_one_left (norm_nonneg (T u)) hi
  have h₂ := mul_le_of_le_one_left (show 0 ≤ |⟪u,x⟫| * ‖T u‖ by positivity)
    (show 1-a ≤ 1 by linarith)
  linarith
end P21481
