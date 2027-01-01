import P21481.PlaneAverage
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

/-- The vertical derivative estimate needed at the two boundaries. -/
def PlaneHeightGrowth (c C : ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  ∀ p t, |deriv (H p) t| ≤ C*Real.sqrt (1+|p|+Real.sqrt (4*c*|t|))

theorem planeAverage_bound {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {H : ℝ → ℝ → ℝ}
    (hd : ∀ p, Differentiable ℝ (H p)) (hb : PlaneHeightGrowth c C H)
    {y : ℝ} (hy : 0 < y) (p : ℝ) :
    planeTrace (planeAverage H) p y ≤ (2*C)*Real.sqrt (1+|p|+Real.sqrt (4*c*y)) := by
  let M := C*Real.sqrt (1+|p|+Real.sqrt (4*c*y))
  have h1 (t : ℝ) (ht : |t| ≤ y) : |deriv (H p) t| ≤ M :=
    (hb p t).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by positivity))))) hC)
  have h2 (t : ℝ) (ht : t ∈ Icc 0 y) : ‖deriv (planeAverage H p) t‖ ≤ M := by
    have he : |t| ≤ y := by rw [abs_of_nonneg ht.1]; exact ht.2
    have h := h1 (-t) (by rwa [abs_neg])
    rw [Real.norm_eq_abs,(planeAverage_dy p (hd p) t).deriv,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_sub (deriv (H p) t) (deriv (H p) (-t)),h1 t he]
  have h := (convex_Icc (0:ℝ) y).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (planeAverage_dy p (hd p) t).differentiableAt) h2
    (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le)
  rw [planeAverage_zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hy.le] at h
  have ha := h2 y (right_mem_Icc.mpr hy.le)
  rw [Real.norm_eq_abs] at ha
  rw [planeTrace,abs_div,abs_of_pos hy,mul_assoc]
  exact (add_le_add ha ((div_le_iff₀ hy).mpr h)).trans_eq (two_mul M).symm

end
end P21481
