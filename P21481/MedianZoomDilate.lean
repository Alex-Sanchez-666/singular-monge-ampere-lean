import P21481.MedianProfileBall
import P21481.MedianRankCondition
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem median_zoom_dilate {d : ℕ} (hd : 0 < d) (u : E → ℝ)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (x : E) :
    medianZoom d u a ((s^d) • x) = s • medianZoom d u (a*s^d) x := by
  rw [medianZoom,medianZoom,smul_smul a,Real.mul_rpow ha.le (by positivity),
    Real.pow_rpow_inv_natCast hs.le hd.ne',smul_smul,mul_inv,← mul_assoc,mul_comm s,
    mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
end P21481
