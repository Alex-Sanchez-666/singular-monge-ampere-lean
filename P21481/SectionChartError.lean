import P21481.SectionFrozenChart
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem section_chart_error (T : E ≃ₜ E) {v : E → ℝ} {t l M e : ℝ}
    (hh : 0 ≤ h) (ht : 0 < t) (hM : t*h ≤ M)
    (he : ∀ y ∈ D, |(u y + h) - (v y + l)| ≤ e*h) :
    ∀ z ∈ T '' D, |(t * u (T.symm z) + t*h) - (t * v (T.symm z) + t*l)| ≤ |e| * M := by
  rintro _ ⟨y,hy,rfl⟩
  rw [T.symm_apply_apply,← mul_add,← mul_add,← mul_sub,abs_mul,abs_of_pos ht]
  calc
      _ ≤ t * (|e| * h) := mul_le_mul_of_nonneg_left
        ((he y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self e) hh)) ht.le
      _ = |e| * (t*h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (abs_nonneg e)
end P21481
