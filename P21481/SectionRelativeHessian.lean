import P21481.SectionHessianTest
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [FiniteDimensional ℝ E] in
theorem section_form_bound (P : E →L[ℝ] E) (y : E) :
    |⟪P y,y⟫| ≤ ‖P‖ * ‖y‖^2 := by
  rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (P.le_opNorm y) (norm_nonneg y))

omit [FiniteDimensional ℝ E] in
theorem section_relative_hessian {P Q U V : E →L[ℝ] E} {t κ e : ℝ}
    (L : E → E) (ht : 0 < t) (hk : 0 < κ)
    (hp : P.IsSymmetric) (hq : Q.IsSymmetric)
    (hP : ∀ y, ⟪P y,y⟫ = t * ⟪U (L y),L y⟫)
    (hQ : ∀ y, ⟪Q y,y⟫ = t * ⟪V (L y),L y⟫)
    (hU : ∀ z, κ * ‖z‖^2 ≤ ⟪U z,z⟫) (he : ‖U-V‖ ≤ e) :
    ‖P-Q‖ ≤ (e/κ)*‖P‖ := by
  have he' := (norm_nonneg _).trans he
  refine section_operator_bound hp hq (by positivity) ?_
  intro y hy
  have hlow : κ * (t * ‖L y‖^2) ≤ ‖P‖ := by
    have hb := section_form_bound P y
    rw [hy,one_pow,mul_one] at hb
    calc
      _ = t * (κ * ‖L y‖^2) := by ring
      _ ≤ t * ⟪U (L y),L y⟫ := mul_le_mul_of_nonneg_left (hU _) ht.le
      _ ≤ _ := by rw [← hP]; exact (le_abs_self _).trans hb
  have hd := section_form_bound (U-V) (L y)
  rw [sub_apply,inner_sub_left] at hd
  rw [hP,hQ,← mul_sub,abs_mul,abs_of_pos ht]
  calc
    _ ≤ t * (e * ‖L y‖^2) := mul_le_mul_of_nonneg_left
      (hd.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))) ht.le
    _ = (e/κ) * (κ * (t * ‖L y‖^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
end P21481
