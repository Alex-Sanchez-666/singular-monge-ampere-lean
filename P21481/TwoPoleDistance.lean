import P21481.PoleLineDistance
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

omit [FiniteDimensional ℝ E] in
theorem two_pole_distance {e : E} (he : ‖e‖ = 1) (x : E) :
    dist x (‖x‖ • e) ≤ 2 * ‖x - ⟪e,x⟫ • e‖ ∨
    dist x (-(‖x‖ • e)) ≤ 2 * ‖x - ⟪e,x⟫ • e‖ := by
  have hh := abs_norm_sub_norm_le (⟪e,x⟫ • e) x
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,norm_sub_rev] at hh
  rcases le_total 0 ⟪e,x⟫ with h|h
  · left
    rw [abs_of_nonneg h] at hh
    apply (dist_triangle x (⟪e,x⟫ • e) _).trans
    rw [dist_eq_norm,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,two_mul]
    exact add_le_add le_rfl hh
  right
  rw [abs_of_nonpos h] at hh
  apply (dist_triangle x (⟪e,x⟫ • e) _).trans
  rw [dist_eq_norm,dist_eq_norm,← neg_smul,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,two_mul]
  rw [show ⟪e,x⟫ - -‖x‖ = -(-⟪e,x⟫ - ‖x‖) by ring,abs_neg]
  exact add_le_add le_rfl hh
end P21481
