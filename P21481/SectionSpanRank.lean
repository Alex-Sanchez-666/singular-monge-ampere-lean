import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem section_span_rank_lt [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hc : Convex ℝ K)
    (hz : (0:E) ∈ K) (hm : μ K = 0) :
    Module.finrank ℝ (Submodule.span ℝ K) < Module.finrank ℝ E := by
  by_contra! hh
  have ht := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le (Submodule.span ℝ K)) hh)
  have ha : affineSpan ℝ K = ⊤ := by
    apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0,hz⟩).mpr
    rw [vectorSpan_eq_span_vsub_set_right ℝ hz]
    simpa using ht
  have hi := hc.interior_nonempty_iff_affineSpan_eq_top.mpr ha
  exact (isOpen_interior.measure_pos μ hi).not_ge ((measure_mono interior_subset).trans_eq hm)

end P21481
