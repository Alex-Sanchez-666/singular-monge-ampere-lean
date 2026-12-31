import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem moving_loss_limit {W : ℕ → ℝ} {Z : ℕ → E} {w : ℝ} {z : E}
    (hw : Tendsto W atTop (𝓝 w)) (hz : Tendsto Z atTop (𝓝 z))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : ℕ → E) (p : E) (ha : Tendsto a atTop (𝓝 p)) :
    Tendsto (fun n => ENNReal.ofReal (W (φ n)) *
      ENNReal.ofReal (‖Z (φ n) - a n‖^2)) atTop
      (𝓝 (ENNReal.ofReal w * ENNReal.ofReal (‖z - p‖^2))) :=
  ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (hw.comp hφ.tendsto_atTop))
    (Or.inr ENNReal.ofReal_ne_top)
    (ENNReal.tendsto_ofReal (((hz.comp hφ.tendsto_atTop).sub ha).norm.pow 2))
    (Or.inr ENNReal.ofReal_ne_top)

end P21481
