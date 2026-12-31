import P21481.ScaleMeasure
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

open scoped Pointwise
theorem radial_chart_scale (W : Submodule ℝ E) [Nontrivial W]
    (ν : Measure W) [ν.IsAddHaarMeasure] (T U : W ≃ₗ[ℝ] W)
    {a : ℝ} (ha : 0 < a) (he : ∀ z : W, (T z:E) = a • (U z:E)) :
    (singularRadialMeasure ν).map (fun z : W => (U z:E)) =
      ENNReal.ofReal a • (singularRadialMeasure ν).map (fun z : W => (T z:E)) := by
  have hf (L : W ≃ₗ[ℝ] W) : Measurable (fun z : W => (L z:E)) :=
    (continuous_subtype_val.comp L.toLinearMap.continuous_of_finiteDimensional).measurable
  ext1 S hS
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (hf U) hS,Measure.map_apply (hf T) hS,
    ← radial_smul ν ha (hf T hS)]
  congr 1
  ext z
  constructor
  · intro hz
    refine ⟨a⁻¹ • z,?_,smul_inv_smul₀ ha.ne' z⟩
    change (T (a⁻¹ • z):E) ∈ S
    rw [he,map_smul,Submodule.coe_smul,smul_inv_smul₀ ha.ne']
    exact hz
  rintro ⟨x,hx,rfl⟩
  change (U (a • x):E) ∈ S
  rw [map_smul,Submodule.coe_smul,← he]
  exact hx

end P21481
