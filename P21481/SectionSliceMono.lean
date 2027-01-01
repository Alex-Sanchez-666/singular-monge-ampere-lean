import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in

theorem section_slice_mono (V : Submodule ℝ E) (κ : Measure V) [κ.IsAddHaarMeasure]
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : t ≤ s) :
    κ.real (V.subtype ⁻¹' sectionAt univ f t) ≤ κ.real (V.subtype ⁻¹' sectionAt univ f s) := by
  have hk := sectionAt_isCompact (u:=f) one_pos (ht.le.trans hs) (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  obtain ⟨B,_,hb⟩ := hk.isBounded.exists_pos_norm_le
  refine measureReal_mono (preimage_mono (sectionAt_mono hs)) ?_
  have hi : V.subtype ⁻¹' sectionAt univ f s ⊆ closedBall (0:V) B := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (hb _ hx)
  exact ((measure_mono hi).trans_lt measure_closedBall_lt_top).ne

end P21481
