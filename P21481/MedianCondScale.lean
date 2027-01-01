import P21481.GradientRegions
import P21481.ScaleMeasure
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem median_cond_scale (ν : Measure E) {r : ℝ} (hr : 0 < r)
    (hp : ν (ball 0 1) ≠ 0) (hf : ν (ball 0 1) ≠ ∞)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hl : ∀ S : Set E, MeasurableSet S → ν (r • S) = c * ν S) :
    (ProbabilityTheory.cond ν (ball 0 1)).map (fun x => r • x) =
      ProbabilityTheory.cond ν (ball 0 r) := by
  have he : r • ball (0:E) 1 = ball (0:E) r := by
    rw [_root_.smul_ball hr.ne',smul_zero,Real.norm_of_nonneg hr.le,mul_one]
  ext1 A hA
  have hm : Measurable (fun x : E => r • x) := measurable_const_smul _
  have hs : ball (0:E) r ∩ A = r • (ball 0 1 ∩ (fun x => r • x) ⁻¹' A) := by
    rw [← he]
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,hy⟩,rfl⟩
    rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hy⟩
  rw [Measure.map_apply hm hA,cond_apply measurableSet_ball,cond_apply measurableSet_ball,
    hs,hl _ (measurableSet_ball.inter (hm hA)),← he,hl _ measurableSet_ball]
  apply (ENNReal.mul_right_inj (mul_ne_zero hc hp) (ENNReal.mul_ne_top hc' hf)).mp
  rw [← mul_assoc, mul_assoc c _ (ν (ball 0 1))⁻¹,
    ENNReal.mul_inv_cancel hp hf,mul_one,← mul_assoc (c * ν (ball 0 1)),
    ENNReal.mul_inv_cancel (mul_ne_zero hc hp) (ENNReal.mul_ne_top hc' hf),one_mul]
end P21481
