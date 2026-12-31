import P21481.PoleDistance
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

omit [FiniteDimensional ℝ E] in
theorem pole_line_distance (w : OrthonormalBasis (Fin d) ℝ E) {x e : E} {b : ℝ}
    (he : ‖e‖ = 1) (hb : 0 ≤ b) (hx : ‖x‖ < 1) (ht : x ∉ shortTail w 1 b) :
    ‖x - ⟪e,x⟫ • e‖ ≤ d*b + 2*‖w 0-e‖ := by
  have h₁ : ‖⟪w 0,x⟫ • (w 0-e)‖ ≤ ‖w 0-e‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (by rw [w.norm_eq_one,one_mul]; exact hx.le)
  have h₂ : ‖⟪w 0-e,x⟫ • e‖ ≤ ‖w 0-e‖ := by
    rw [norm_smul,he,mul_one,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx.le)
  have h : x - ⟪e,x⟫ • e = (x - ⟪w 0,x⟫ • w 0) +
      (⟪w 0,x⟫ • (w 0-e) + ⟪w 0-e,x⟫ • e) := by
    rw [inner_sub_left,sub_smul,smul_sub]
    abel
  rw [h,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (pole_distance w hb hx ht)
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)))
end P21481
