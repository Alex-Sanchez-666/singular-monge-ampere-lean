import P21481.SphereOrthogonalPreserving
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_sphere_linear (μ : Measure E) [μ.IsAddHaarMeasure] (m : E) :
    ∫ θ : sphere (0:E) 1, ⟪(θ:E),m⟫ ∂μ.toSphere = 0 := by
  let R : E →ₗ[ℝ] E := -LinearMap.id
  have hr (x : E) : ‖R x‖ = ‖x‖ := by simp [R]
  have ht := sphere_orthogonal_preserving μ R hr
  have hm : Measurable (fun θ : sphere (0:E) 1 => ⟪(θ:E),m⟫) := by fun_prop
  have he := integral_map (μ := μ.toSphere) ht.measurable.aemeasurable hm.aestronglyMeasurable
  rw [ht.map_eq] at he
  simp only [R,LinearMap.neg_apply,LinearMap.id_apply,inner_neg_left,integral_neg] at he
  linarith

end P21481
