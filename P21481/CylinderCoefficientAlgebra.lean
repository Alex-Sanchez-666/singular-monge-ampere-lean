import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_coefficient_algebra {c d ω j : ℝ} {m : ℝ≥0∞} {k : ℕ}
    (hk : 0 < k) (hc : 0 < c) (hd : 0 < d) (hw : 0 < ω) (hj : 0 < j)
    (he : ENNReal.ofReal d * m =
      ENNReal.ofReal ((c*(1+1/(k:ℝ)))^k * ω) * ENNReal.ofReal j) :
    c = (d*m.toReal/(ω*j))^((k:ℝ)⁻¹) / (1+1/(k:ℝ)) := by
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hj.le] at h
  rw [h,mul_assoc _ ω j,mul_div_cancel_right₀ _ (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hk.ne',mul_div_cancel_right₀ _ (by positivity)]

end P21481
