import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fiber_power_cancel {k l d : ℕ} (hd : k + l = d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r^l) * ENNReal.ofReal (r ^ (1-(d:ℝ))) =
      ENNReal.ofReal (r ^ (1-(k:ℝ))) := by
  rw [← ENNReal.ofReal_mul (pow_pos hr _).le,← Real.rpow_natCast,← Real.rpow_add hr]
  have he : (l:ℝ) + (1-(d:ℝ)) = 1-(k:ℝ) := by rw [← hd,Nat.cast_add]; ring
  rw [he]
end P21481
