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

noncomputable def angularLoss (r z : ℝ) : ℝ := r * (z-1) * (1-(z^2)⁻¹)

theorem angular_loss_factor (r : ℝ) {z : ℝ} (hz : 0 < z) :
    angularLoss r z = r * (z-1)^2 * (z+1) / z^2 := by
  unfold angularLoss
  field_simp
  ring

theorem angular_loss_nonneg {r z : ℝ} (hr : 0 ≤ r) (hz : 0 < z) :
    0 ≤ angularLoss r z := by
  rw [angular_loss_factor r hz]
  positivity

theorem angular_loss_zero {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    angularLoss r z = 0 ↔ z = 1 := by
  constructor
  · intro he
    by_contra hn
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    rw [angular_loss_factor r hz] at he
    exact (show 0 < r * (z-1)^2 * (z+1) / z^2 by positivity).ne' he
  rintro rfl
  simp [angularLoss]

end P21481
