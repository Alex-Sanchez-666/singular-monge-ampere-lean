import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]


theorem variance_loss_measurable (ν : Measure E)
    {D : Set E} (ho : IsOpen D) (hs : ∀ᵐ y ∂ν, y ∈ D)
    {V : E → ℝ} (hv : ContinuousOn V D)
    {Z : E → E} (hz : ContinuousOn Z D) (a : E) :
    AEMeasurable (fun y => ENNReal.ofReal (Real.exp (-(V y))) *
      ENNReal.ofReal (‖Z y - a‖^2)) ν := by
  classical
  let f := fun y => Real.exp (-(V y)) * ‖Z y - a‖^2
  have hc : ContinuousOn f D := (Real.continuous_exp.comp_continuousOn hv.neg).mul ((hz.sub continuousOn_const).norm.pow 2)
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0:ℝ))) ho.measurableSet
  apply hm.ennreal_ofReal.aemeasurable.congr
  filter_upwards [hs] with y hy
  simp [hy,f,ENNReal.ofReal_mul (Real.exp_pos _).le]

end P21481
