import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481


theorem gauge_ray_split {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (u : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((d+1:ℝ)/h)*d*t^(d-1)) * (f t * u) ∂volume) =
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(d-1)) * f t ∂volume) *
        (ENNReal.ofReal (((d+1:ℝ)/h)*d) * u) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t^(d-1)) * f t) := by fun_prop
  rw [← lintegral_mul_const _ hm]
  apply lintegral_congr
  intro t
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((d+1:ℝ)/h)*d)]
  ac_rfl

end P21481
