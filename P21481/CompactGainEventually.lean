import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem compact_gain_eventually {A : ℕ → NonemptyCompacts E} {K : NonemptyCompacts E}
    (ha : Tendsto A atTop (𝓝 K)) {S : Set E} (hs : IsCompact S)
    {U : Set ℝ} (hu : IsOpen U) (hi : ∀ x ∈ S, bodyGain K x 0 ∈ U) :
    ∀ᶠ i in atTop, ∀ x ∈ S, bodyGain (A i) x 0 ∈ U := by
  apply hs.induction_on (p := fun T => ∀ᶠ i in atTop, ∀ x ∈ T, bodyGain (A i) x 0 ∈ U)
  · simp
  · intro s t hst he
    exact he.mono fun _ h x hx => h x (hst hx)
  · intro s t h g
    filter_upwards [h,g] with i h₁ h₂ x hx
    exact hx.elim (h₁ x) (h₂ x)
  intro x hx
  have ht : Tendsto (fun z : ℕ × E => bodyGain (A z.1) z.2 0)
      (atTop ×ˢ 𝓝 x) (𝓝 (bodyGain K x 0)) :=
    bodyGain_tendsto 0 (ha.comp tendsto_fst) tendsto_snd
      (bodyGain_rank_continuous K 0).continuousAt
  obtain ⟨I,hI,V,hV,hm⟩ := Filter.mem_prod_iff.mp (ht (hu.mem_nhds (hi x hx)))
  refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,?_⟩
  filter_upwards [hI] with i hi' y hy
  exact hm (show (i,y) ∈ I ×ˢ V from ⟨hi',hy⟩)

end P21481
