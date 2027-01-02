import P21481.BMGrid
import P21481.BMCutContinuous
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise
namespace P21481
variable {ι : Type*} [Fintype ι]

variable {U V : Set (ι → ℝ)} {T : Finset (ι × ℝ)}

theorem bm_cut_value (hV : BMGrid V T) (i : ι) (m : ℝ) (hm : 0 ≤ m)
    (hv : m ≤ volume.real V) : ∃ t : ℝ, volume.real (bmBelow V i t) = m := by
  obtain ⟨ho,hf,l,u,hs,_⟩ := hV
  have hlo : bmBelow V i (l i) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact lt_asymm ((hs hx.1) i).1 hx.2
  have hhi : bmBelow V i (max (l i) (u i)) = V := by
    exact Subset.antisymm inter_subset_left fun x hx =>
      ⟨hx,((hs hx) i).2.trans_le (le_max_right _ _)⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (le_max_left (l i) (u i))
    (bm_cut_continuous ho hf i).continuousOn (show m ∈ _ from
      ⟨by simp [hlo,hm], by simpa only [hhi] using hv⟩)
  exact ⟨t,ht⟩

/-- Match as much of the lower piece as possible. The same side attains
the smaller mass on both pieces, so the two lower bounds add. -/
theorem bm_match_cut (ho : IsOpen U) (hf : volume U ≠ ∞) (hV : BMGrid V T)
    (i : ι) (r : ℝ) : ∃ t : ℝ,
    min (volume.real U) (volume.real V) ≤
      min (volume.real (bmBelow U i r)) (volume.real (bmBelow V i t)) +
      min (volume.real (bmAbove U i r)) (volume.real (bmAbove V i t)) := by
  obtain ⟨t,ht⟩ := bm_cut_value hV i (min (volume.real (bmBelow U i r)) (volume.real V))
    (le_min measureReal_nonneg measureReal_nonneg) (min_le_right _ _)
  refine ⟨t,?_⟩
  have hu := bm_split_mass ho hf i r
  have hv := bm_split_mass hV.1 hV.2.1 i t
  have ha := min_le_left (volume.real U) (volume.real V)
  have hb := min_le_right (volume.real U) (volume.real V)
  rw [min_eq_right (ht.le.trans (min_le_left _ _)),add_min]
  apply le_min
  · rcases le_total (volume.real (bmBelow U i r)) (volume.real V) with h|h
    · rw [min_eq_left h] at ht
      linarith
    rw [min_eq_right h] at ht
    exact hb.trans (by rw [ht];exact le_add_of_nonneg_right measureReal_nonneg)
  exact hb.trans hv.ge
end P21481
