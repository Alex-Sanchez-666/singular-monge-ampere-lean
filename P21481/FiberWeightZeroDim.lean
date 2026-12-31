import P21481.ProjectedWeight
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


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [BorelSpace F] in
theorem fiber_weight_zero_dim (κ : Measure F)
    (e : (V × F) ≃L[ℝ] E) (D : Set E) (c : ℝ≥0∞)
    (hd : Module.finrank ℝ F = 0) {z : V} (hz : ∃ q, e (z,q) ∈ D) :
    fiberWeight κ e D c z = c * κ univ := by
  have : Subsingleton F := Module.finrank_zero_iff.mp hd
  obtain ⟨q,hq⟩ := hz
  have he : {p : F | e (z,p) ∈ D} = univ := eq_univ_of_forall fun p => by
    rw [Subsingleton.elim p q]
    exact hq
  rw [fiberWeight,he]

end P21481
