import P21481.SchauderProfile
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K c r : ℝ} {B : E →L[ℝ] E}

noncomputable def schDilation (f : E → ℝ) (x : E) (r : ℝ) (w : E) :=
  f (r⁻¹ • (w-x)) / (r ^ Module.finrank ℝ E * (∫ v, f v ∂μ))

theorem schDilation_mass {f : E → ℝ} (hf : 0 < ∫ v, f v ∂μ)
    (x : E) (hr : 0 < r) : (∫ w, schDilation μ f x r w ∂μ) = 1 := by
  unfold schDilation
  rw [integral_div,← integral_add_left_eq_self x (μ:=μ)
    (f:=fun w => f (r⁻¹ • (w-x)))]
  simp only [add_sub_cancel_left]
  rw [Measure.integral_comp_inv_smul_of_nonneg μ f hr.le,smul_eq_mul,div_self (by positivity)]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem schDilation_zero (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v)
    (hr : 0 < r) {x w : E} (hw : w ∉ closedBall x r) :
    schDilation μ (schProfile c B) x r w = 0 := by
  unfold schDilation
  rw [schProfile_zero hl,zero_div]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,← div_eq_inv_mul,le_div_iff₀ hr,
    one_mul,← dist_eq_norm]
  exact (lt_of_not_ge (fun h => hw (mem_closedBall.mpr h))).le

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem schDilation_smooth (c : ℝ) (B : E →L[ℝ] E) (x : E) (r : ℝ) :
    ContDiff ℝ 2 (schDilation μ (schProfile c B) x r) :=
  ((schProfile_smooth c B).comp (contDiff_const.smul
    (contDiff_id.sub contDiff_const))).div_const _

end P21481
