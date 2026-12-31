import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem moving_open_lower {σ : ℕ → Measure E} {ρ : Measure E} [Measure.InnerRegular ρ]
    (hs : CompactTestLimit σ ρ) {D : Set E} (ho : IsOpen D) {S : ℕ → Set E}
    (hi : ∀ K : Set E, IsCompact K → K ⊆ D → ∀ᶠ i in atTop, K ⊆ S i)
    {a : ℝ≥0∞} (ha : a < ρ D) : ∀ᶠ i in atTop, a < σ i (S i) := by
  obtain ⟨K,hK,hk,hlt⟩ := ho.measurableSet.exists_lt_isCompact ha
  obtain ⟨L,hl,_,hkl,hld⟩ := exists_compact_closed_between hk ho hK
  obtain ⟨g,hg,hc,hn,_,hb⟩ := compact_test_between hk isOpen_interior hkl
  filter_upwards [hi L hl hld,(hs g hg hc hn).eventually
    (Ioi_mem_nhds (hlt.trans_le (hb ρ).1))] with i hi' ht
  exact lt_of_lt_of_le ht ((hb (σ i)).2.trans (measure_mono (interior_subset.trans hi')))

end P21481
