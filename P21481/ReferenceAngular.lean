import P21481.ViewAngularLaw
import P21481.BallDifferentiable
import P21481.BallSupport
import P21481.LimitGradientLaw
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem reference_angular (μ : Measure E) [μ.IsAddHaarMeasure] (hd : 1 < Module.finrank ℝ E) :
    ∃ α : Measure E, AngularRepresentation (⊤ : Submodule ℝ E) (singularRadialMeasure μ) α := by
  let Q := ContinuousLinearMap.id ℝ E
  have ht : LinearMap.range Q.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr (fun y => ⟨y,rfl⟩)
  have hp : ProjectedViewLaw μ Q 1 (singularRadialMeasure μ) := by
    right
    constructor
    · rw [ht,finrank_top]
      exact hd
    have hm : (singularRadialMeasure μ).map Q = singularRadialMeasure μ := Measure.map_id
    dsimp only
    rw [hm,singularRadialMeasure_ball μ one_pos]
    simp
  rw [← ht]
  exact hp.angular (by simp [Q]) one_pos

end P21481
