import P21481.AxisNorm
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

omit [FiniteDimensional ℝ E] in
theorem moving_pole_error (Q D : E →L[ℝ] E) {v : E}
    (hq : ∀ x, ⟪Q v,Q x⟫ • Q v = Q x) (hv : ‖Q v‖ = 1)
    {u : E} {z : E} (hz : ‖z‖ = 1) (ho : ⟪z,u⟫ = 0) (x : E) :
    |⟪z,D x⟫| ≤ (‖D-Q‖ + ‖Q‖ * ‖Q v-u‖) * ‖x‖ := by
  have hi : |⟪Q v,Q x⟫| ≤ ‖Q‖ * ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [hv,one_mul]; exact Q.le_opNorm x)
  have he : ⟪z,D x⟫ = ⟪z,(D-Q) x + ⟪Q v,Q x⟫ • (Q v-u)⟫ := by
    rw [smul_sub,hq,sub_apply,← add_sub_assoc,sub_add_cancel,
      inner_sub_right,real_inner_smul_right,ho,mul_zero,sub_zero]
  rw [he]
  apply (abs_real_inner_le_norm _ _).trans
  rw [hz,one_mul,add_mul,mul_right_comm ‖Q‖]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add ((D-Q).le_opNorm x) (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
end P21481
