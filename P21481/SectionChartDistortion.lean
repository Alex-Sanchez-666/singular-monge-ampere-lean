import P21481.SectionRelativeHessian
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [FiniteDimensional ℝ E] in
theorem section_chart_distortion {P U : E →L[ℝ] E} {κ t M K : ℝ}
    (L : E → E) (ht : 0 < t) (hh : 0 < h) (hM : t*h ≤ M)
    (hP : ∀ y, ⟪P y,y⟫ = t⁻¹ * ⟪U (L y),L y⟫)
    (hU : ∀ z, κ * ‖z‖^2 ≤ ⟪U z,z⟫) (hK : ‖P‖ ≤ K) (y : E) :
    κ * ‖L y‖^2 * h ≤ M*K*‖y‖^2 := by
  have hk := (norm_nonneg _).trans hK
  have he : ⟪U (L y),L y⟫ = t * ⟪P y,y⟫ := by rw [hP,mul_inv_cancel_left₀ ht.ne']
  calc
    _ ≤ ⟪U (L y),L y⟫ * h := mul_le_mul_of_nonneg_right (hU _) hh.le
    _ = t*h*⟪P y,y⟫ := by rw [he]; ring
    _ ≤ t*h*(K*‖y‖^2) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((section_form_bound P y).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))) (by positivity)
    _ ≤ _ := by rw [mul_assoc M]; exact mul_le_mul_of_nonneg_right hM (by positivity)

theorem section_distortion_radius {κ M K : ℝ} (hk : 0 < κ) (hM : 0 < M)
    (hK : 0 < K) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∀ h y z : ℝ, 0 < h → 0 ≤ y → y < c * Real.sqrt h →
      κ * z^2 * h ≤ M*K*y^2 → z < r := by
  let c := Real.sqrt (κ*r^2/(M*K))
  refine ⟨c,by unfold c; positivity,?_⟩
  intro h y z hh hy hsmall hb
  have he : M*K*(c * Real.sqrt h)^2 = κ*r^2*h := by
    unfold c
    rw [mul_pow,Real.sq_sqrt hh.le,Real.sq_sqrt (by positivity)]
    field_simp
  have hz := hb.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsmall hy
    (by norm_num : (2:ℕ) ≠ 0)) (mul_pos hM hK))
  rw [he] at hz
  have hsq := (mul_lt_mul_iff_right₀ hk).mp ((mul_lt_mul_iff_left₀ hh).mp hz)
  nlinarith
end P21481
