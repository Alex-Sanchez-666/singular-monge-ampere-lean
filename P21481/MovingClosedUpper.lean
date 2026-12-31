import P21481.FiniteTailSlack
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem moving_closed_upper {σ : ℕ → Measure E} {ρ : Measure E} [Measure.OuterRegular ρ]
    (hs : CompactTestLimit σ ρ) {D : Set E} (hd : IsClosed D) {S : ℕ → Set E}
    (hi : ∀ K : Set E, IsCompact K → K ⊆ Dᶜ → ∀ᶠ i in atTop, K ⊆ (S i)ᶜ)
    {M : ℝ≥0∞} (hf : M < ∞)
    (ht : ∀ (i n : ℕ), (n:ℝ≥0∞) * σ i {x | x ∈ S i ∧ (n:ℝ) ≤ ‖x‖} ≤ M)
    {b : ℝ≥0∞} (hb : ρ D < b) : ∀ᶠ i in atTop, σ i (S i) < b := by
  obtain ⟨U,hdu,hu,hu'⟩ := Set.exists_isOpen_lt_of_lt D b hb
  obtain ⟨n,hn,hnb⟩ := finite_tail_slack hu' hf
  let B := closedBall (0:E) (n:ℝ)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨L,hl,_,hkl,hlu⟩ := exists_compact_closed_between (hB.inter_right hd) hu
    (inter_subset_right.trans hdu)
  obtain ⟨g,hg,hc,hg0,_,hbound⟩ := compact_test_between hl hu hlu
  have he := hi (B \ interior L) (hB.diff isOpen_interior)
    (fun _ hx hx' => hx.2 (hkl ⟨hx.1,hx'⟩))
  have htend := (hs g hg hc hg0).add_const (M * (n:ℝ≥0∞)⁻¹)
  have hsmall := htend.eventually (Iio_mem_nhds
    (lt_of_le_of_lt (add_le_add (hbound ρ).2 le_rfl) hnb))
  filter_upwards [he,hsmall] with i hi' hlt
  have hsub : S i ⊆ L ∪ {x | x ∈ S i ∧ (n:ℝ) ≤ ‖x‖} := by
    intro x hx
    by_cases h : (n:ℝ) ≤ ‖x‖
    · exact Or.inr ⟨hx,h⟩
    left
    by_contra h'
    exact hi' ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge h),fun hy => h' (interior_subset hy)⟩ hx
  exact lt_of_le_of_lt (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (hbound (σ i)).1 (scale_tail_le hn (ht i n)))) hlt

end P21481
