import P21481.BallJacobian
import P21481.InverseConstruction
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem ball_density_pos : 0 < (μ.real (ball (0:E) 1))⁻¹ := by
  apply inv_pos.mpr
  exact ENNReal.toReal_pos (measure_ball_pos μ (0:E) one_pos).ne' measure_ball_ne_top

omit [BorelSpace E] in
theorem ball_density {n : ℕ} (he : Module.finrank ℝ E = n+1) {y : E} (hy : y ≠ 0) :
    inverseDensity μ (ballRank n) (ballJac n) y = (μ.real (ball (0:E) 1))⁻¹ := by
  have hv := inv_pos.mp (ball_density_pos μ)
  rw [inverseDensity,ballJac_det n hy,abs_of_pos (by positivity),ballRank_norm,he,
    show 1-((n+1:ℕ):ℝ) = -(n:ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity),Real.rpow_natCast,← pow_mul,← pow_mul,mul_comm n (n+1)]
  push_cast
  field_simp
end P21481
