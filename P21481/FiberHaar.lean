import P21481.ProjectedSublevel
import Mathlib.MeasureTheory.Measure.Haar.Unique
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem fiber_haar (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (κ : Measure F) [κ.IsAddHaarMeasure]
    (e : (V × F) ≃L[ℝ] E) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ S : Set E, MeasurableSet S →
      μ S = ∫⁻ z, c * κ {q : F | e (z,q) ∈ S} ∂ν := by
  have : IsAddHaarMeasure ((ν.prod κ).map e) := e.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := addHaarScalarFactor μ ((ν.prod κ).map e)
  have he : μ = c • (ν.prod κ).map e := isAddLeftInvariant_eq_smul _ _
  have hc : 0 < c := ENNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have hf : c ≠ ∞ := ENNReal.coe_ne_top
  refine ⟨c,hc,hf,?_⟩
  intro S hS
  rw [he,Measure.smul_apply,smul_eq_mul,Measure.map_apply e.continuous.measurable hS,
    Measure.prod_apply (e.continuous.measurable hS),lintegral_const_mul' _ _ hf]
  rfl

end P21481
