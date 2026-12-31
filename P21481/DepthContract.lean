import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem depth_contract {B : ℝ → NonemptyCompacts E}
    (hc : ∀ w > 0, Convex ℝ (B w : Set E)) (hz : ∀ w > 0, (0:E) ∈ (B w : Set E))
    {v : ℝ} (hv : 0 < v) {c : ℝ} (h1 : 1 ≤ c) (x : E) :
    sectionDepth (interior (B v : Set E)) (limitHeight B) v (c • x) ≤
      sectionDepth (interior (B v : Set E)) (limitHeight B) v x := by
  have hp := zero_lt_one.trans_le h1
  have hq := inv_pos.mpr hp
  have hn := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have he : c⁻¹ + (1 - c⁻¹) = 1 := by ring
  unfold sectionDepth
  by_cases h : c • x ∈ interior (B v : Set E)
  · have hx : x ∈ interior (B v : Set E) := by
      simpa only [smul_zero,add_zero,inv_smul_smul₀ hp.ne'] using
        (hc v hv).combo_interior_closure_mem_interior h (subset_closure (hz v hv)) hq hn he
    rw [indicator_of_mem h,indicator_of_mem hx]
    apply sub_le_sub le_rfl
    refine le_csInf (show {w : ℝ | 0 < w ∧ c • x ∈ (B w : Set E)}.Nonempty from
      ⟨v,hv,interior_subset h⟩) ?_
    rintro w ⟨hw,hw'⟩
    have hxw : x ∈ (B w : Set E) := by
      simpa only [smul_zero,add_zero,inv_smul_smul₀ hp.ne'] using
        hc w hw hw' (hz w hw) hq.le hn he
    exact csInf_le (show BddBelow {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
      ⟨0,fun _ ht => ht.1.le⟩) (show w ∈ {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from ⟨hw,hxw⟩)
  rw [indicator_of_notMem h]
  by_cases hx : x ∈ interior (B v : Set E)
  · rw [indicator_of_mem hx]
    exact sub_nonneg.mpr (csInf_le (show BddBelow {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
      ⟨0,fun _ ht => ht.1.le⟩) (show v ∈ {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
        ⟨hv,interior_subset hx⟩))
  rw [indicator_of_notMem hx]

end P21481
