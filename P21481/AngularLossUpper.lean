import P21481.AngularLoss
import P21481.LimitFunctionalAC
import P21481.ConcaveRightDerivative
import P21481.LimitSupportConcave
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem angular_loss_upper {r z β : ℝ} (hr : 0 ≤ r) (hb : 0 < β) (hz : β ≤ z) :
    angularLoss r z ≤ r * z + r * (β^2)⁻¹ := by
  have hp := hb.trans_le hz
  have hi : (z^2)⁻¹ ≤ (β^2)⁻¹  := by
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hb)
      (pow_le_pow_left₀ hb.le hz 2)
  unfold angularLoss
  nlinarith [mul_le_mul_of_nonneg_left hi hr,
    show 0 ≤ r * z * (z^2)⁻¹ by positivity]

end P21481
