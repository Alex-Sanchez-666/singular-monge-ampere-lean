import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem angular_loss_expand {β γ H R v : ℝ} (hb : 0 < β) (hg : γ = 1 - β)
    (hh : 0 < H) (hr : 0 < R) (hv : 0 < v) :
    angularLoss R (β * H * R / v) =
      β / v * (H * R ^ 2) - R + γ / β ^ 2 * (v / H) -
      v / β ^ 2 * ((H - v * R⁻¹) / H ^ 2) := by
  subst γ
  unfold angularLoss
  field_simp
  ring

end P21481
