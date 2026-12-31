import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481


theorem gauge_energy_scalar {b r h : ℝ} (hb : 0 < b) (hr : 0 < r) (t : ℝ) :
    ENNReal.ofReal (exp (-(r^b))) * ENNReal.ofReal (h / (b*r^b) * t) =
      ENNReal.ofReal (exp (-(r^b)) * (1 / (b*r^b))) * ENNReal.ofReal (h*t) := by
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end P21481
