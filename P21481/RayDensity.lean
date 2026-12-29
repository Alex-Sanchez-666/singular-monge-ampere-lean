import P21481.RayDeterminant
import P21481.RayRatio
import P21481.RadialImageChange
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ray_density_formula {a : ℕ} (hd : Module.finrank ℝ E = a+3)
    (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    inverseDensity μ (rayF e a) (rayJ e a) y =
      ((2*((a:ℝ)+2))^(a+2)/μ.real (ball (0:E) 1)) *
        ((a:ℝ)+4*rayU e y) / (‖rayF e a y‖/rayL e a y)^(a+2) := by
  have hu := (rayU_bounds he hb).1
  have hl := rayL_pos a hb
  rw [inverseDensity,rayJ_det hd he hb,abs_of_pos (by positivity),hd,
    show 1-((a+3:ℕ):ℝ) = -((a+2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,div_pow]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  have h : (a:ℝ)+3 ≠ 0 := by positivity
  field_simp
end P21481
