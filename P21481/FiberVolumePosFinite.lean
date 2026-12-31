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
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ F] [BorelSpace F] in
theorem fiber_volume_pos_finite (κ : Measure F) [κ.IsAddHaarMeasure]
    (e : (V × F) ≃L[ℝ] E) {D : Set E} (ho : IsOpen D)
    {z : V} (hz : ∃ q, e (z,q) ∈ D)
    {K : Set E} (hk : IsCompact K) (hb : ∀ q, e (z,q) ∈ D → e (z,q) ∈ K) :
    0 < κ {q : F | e (z,q) ∈ D} ∧ κ {q : F | e (z,q) ∈ D} ≠ ∞ := by
  have hu : IsOpen {q : F | e (z,q) ∈ D} :=
    ho.preimage (e.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨hu.measure_pos κ hz,ne_top_of_le_ne_top
    ((hk.image (continuous_snd.comp e.symm.continuous)).measure_lt_top.ne) (measure_mono ?_)⟩
  intro q hq
  exact ⟨e (z,q),hb q hq,by simp⟩

end P21481
