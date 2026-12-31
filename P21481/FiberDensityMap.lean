import P21481.HeightWeight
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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [BorelSpace E] [BorelSpace V] [BorelSpace F] in
theorem fiber_density_map (μ : Measure E) (ν : Measure V) (κ : Measure F)
    (e : (V × F) ≃L[ℝ] E) {c : ℝ≥0∞}
    (hs : ∀ S : Set E, MeasurableSet S → μ S = ∫⁻ z, c * κ {q : F | e (z,q) ∈ S} ∂ν)
    (P : E → V) (hp : Measurable P) (he : ∀ z q, P (e (z,q)) = z)
    {D : Set E} (hd : MeasurableSet D) :
    (μ.restrict D).map P = ν.withDensity (fiberWeight κ e D c) := by
  ext1 S hS
  rw [Measure.map_apply hp hS,Measure.restrict_apply (hp hS),hs _ ((hp hS).inter hd),
    withDensity_apply _ hS,← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S <;> simp [fiberWeight,he,hz]

end P21481
