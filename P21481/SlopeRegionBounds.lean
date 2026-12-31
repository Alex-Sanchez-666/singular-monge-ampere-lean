import P21481.CompactTestLimit
import P21481.StableSlopeRegions
import P21481.CutIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem slope_region_bounds (u : ℕ → E → ℝ) (v : ℝ) (m : Measure E)
    {σ τ : ℕ → Measure E} {ρ ν : Measure E}
    [IsLocallyFiniteMeasure ρ] [IsLocallyFiniteMeasure ν]
    (hs : CompactTestLimit σ ρ) (ht : CompactTestLimit τ ν)
    (hsσ : ∀ i S, MeasurableSet S → σ i S = m (slopeImage univ (u i) S))
    (htτ : ∀ i S, MeasurableSet S →
      τ i S = m (slopeImage univ (u i) S ∩ sectionAt univ (u i) v)) :
    ν ≤ ρ.restrict (emptySlopeRegion u v)ᶜ ∧ ρ.restrict (fullSlopeRegion u v) ≤ ν := by
  have hle := ht.le hs (by
    intro i
    apply Measure.le_iff.mpr
    intro S hS
    rw [htτ i S hS,hsσ i S hS]
    exact measure_mono inter_subset_left)
  have ho : IsOpen (emptySlopeRegion u v) := stableRegion_open _
  have hz : CompactTestLimit (fun _ => (0 : Measure E)) 0 :=
    fun _ _ _ _ => tendsto_const_nhds
  have hem : ν.restrict (emptySlopeRegion u v) ≤ 0 := by
    apply ht.local_le hz ho
    rintro x ⟨U,hu,hx,he⟩
    refine ⟨U,hu.mem_nhds hx,?_⟩
    filter_upwards [he] with i hi
    ext S hS
    rw [Measure.restrict_apply hS,htτ i _ (hS.inter hu.measurableSet),
      hi _ inter_subset_right,measure_empty]
    simp
  constructor
  · have he := Measure.restrict_add_restrict_compl (μ := ν) ho.measurableSet
    rw [le_antisymm hem (Measure.le_iff.mpr (by intro S _; simp)),zero_add] at he
    exact he.ge.trans (Measure.restrict_mono Subset.rfl hle)
  apply hs.local_le ht (stableRegion_open _)
  rintro x ⟨U,hu,hx,he⟩
  refine ⟨U,hu.mem_nhds hx,?_⟩
  filter_upwards [he] with i hi
  ext S hS
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS,hsσ i _ (hS.inter hu.measurableSet),
    htτ i _ (hS.inter hu.measurableSet),hi _ inter_subset_right]

end P21481
