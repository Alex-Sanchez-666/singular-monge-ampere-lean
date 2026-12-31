import P21481.RegularizedEnergyLe
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481

theorem weighted_energy_le {r η s z R e w : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hz : 0 ≤ z) (hzR : z ≤ R) (hw : 0 ≤ w) :
    ENNReal.ofReal w * ENNReal.ofReal ((r / (r+η))^2 * s + e * z^2) ≤
      ENNReal.ofReal w * ENNReal.ofReal s + ENNReal.ofReal (R^2) * ENNReal.ofReal (w * e) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (regularized_energy_le hr hη hs he hz hzR)) bot_le) ?_
  rw [ENNReal.ofReal_add hs (by positivity),ENNReal.ofReal_mul (sq_nonneg R),
    ENNReal.ofReal_mul hw,mul_add,mul_left_comm (ENNReal.ofReal w) (ENNReal.ofReal (R^2))]

end P21481
