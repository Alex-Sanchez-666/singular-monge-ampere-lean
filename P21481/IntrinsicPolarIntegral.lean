import P21481.SingularPolar
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem intrinsic_polar_integral (W : Submodule ℝ E) [Nontrivial W]
    (ν : Measure W) [ν.IsAddHaarMeasure] (T : W ≃ₗ[ℝ] W)
    (c : ℝ≥0∞) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(c • (singularRadialMeasure ν).map (fun w : W => (T w : E)))) =
      (c * sphereFactor ν) * ∫⁻ θ, ∫⁻ r in Ioi (0:ℝ),
        f (r • (T (θ:W) : E)) ∂volume ∂ν.toSphere := by
  have hm : Measurable (fun w : W => (T w : E)) := measurable_subtype_coe.comp
    (show Measurable T from T.toContinuousLinearEquiv.continuous.measurable)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf hm,
    singular_polar_integral ν _ (show Measurable (fun w : W => f (T w)) from hf.comp hm),
    mul_assoc]
  simp only [map_smul,Submodule.coe_smul_of_tower]
end P21481
