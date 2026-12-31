import P21481.ProjectedSublevel
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem limit_height_mem_iff {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    {y : E} (hy : y ∈ heightDomain B) :
    y ∈ (B v : Set E) ↔ limitHeight B y ≤ v := by
  refine ⟨fun h => csInf_le (show BddBelow {t : ℝ | 0 < t ∧ y ∈ (B t : Set E)} from
    ⟨0,fun _ h' => h'.1.le⟩) (show v ∈ {t : ℝ | 0 < t ∧ y ∈ (B t : Set E)} from ⟨hv,h⟩),?_⟩
  intro h
  obtain ⟨t,hpos,hy'⟩ := hy
  by_contra hn
  have hs : (B v : Set E) ⊆ {y}ᶜ := fun _ hx he => hn ((mem_singleton_iff.mp he) ▸ hx)
  have ha : ∀ᶠ w in 𝓝[>] v, (B w : Set E) ⊆ {y}ᶜ :=
    ht ((NonemptyCompacts.isOpen_subsets_of_isOpen isClosed_singleton.isOpen_compl).mem_nhds hs)
  obtain ⟨w,hw,hw'⟩ := (ha.and self_mem_nhdsWithin).exists
  have he := height_layer_floor B hm hpos (interior_subset hy')
    (Or.inr ⟨hv.trans hw',fun h' => hw h' rfl⟩)
  exact (show v < w from hw').not_ge (he.trans h)

end P21481
