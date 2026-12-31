import P21481.StableSlopeRegions
import P21481.CutIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

theorem compact_eventual_agreement (μ ν : ℕ → Measure X) {K : Set X} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, (μ i).restrict U = (ν i).restrict U) :
    ∀ᶠ i in atTop, (μ i).restrict K = (ν i).restrict K := by
  apply hk.induction_on (p := fun S => ∀ᶠ i in atTop, (μ i).restrict S = (ν i).restrict S)
  · simp
  · intro s t hst he
    exact he.mono fun _ hi => Measure.restrict_congr_mono hst hi
  · intro s t hs ht
    filter_upwards [hs,ht] with i hi hj
    exact Measure.restrict_union_congr.mpr ⟨hi,hj⟩
  intro x hx
  obtain ⟨U,hu,he⟩ := h x hx
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,he⟩

end P21481
