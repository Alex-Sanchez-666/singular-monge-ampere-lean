import P21481.KernelProjectionFactor
import P21481.OrthogonalRadialMap
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_map_factor (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : E →L[ℝ] E) (V : Submodule ℝ E) (ν : Measure V) [ν.IsAddHaarMeasure]
    (hk : 2 ≤ Module.finrank ℝ V) (hf : ∀ x, Q (V.orthogonalProjectionOnto x) = Q x) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ (singularRadialMeasure μ).map Q =
      c • (singularRadialMeasure ν).map (fun v : V => Q v) := by
  obtain ⟨c,hc,ht,he⟩ := orthogonal_radial_map μ V ν hk
  refine ⟨c,hc,ht,?_⟩
  have hm : Measurable (fun v : V => Q v) := Q.continuous.measurable.comp measurable_subtype_coe
  rw [← Measure.map_smul c hm.aemeasurable,← he,Measure.map_map hm
    V.orthogonalProjectionOnto.continuous.measurable]
  exact congrArg (fun f => (singularRadialMeasure μ).map f) (funext hf).symm
end P21481
