import P21481.MedianUniqueRanks
import P21481.MedianRankCoverage
import P21481.MedianImageUpper
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

theorem compact_slope_volume [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure ν]
    {ι : Type*} (F : Ultrafilter ι) {D : ι → Set E} {v : ι → E → ℝ}
    (hc : ConvexOn ℝ univ u)
    (ht : ∀ z, Tendsto (fun i => v i z) (F : Filter ι) (𝓝 (u z)))
    (hv : ∀ᶠ i in (F : Filter ι), ConvexOn ℝ (D i) (v i) ∧ IsOpen (D i))
    (hb : ∀ K : Set E, IsCompact K → ∃ M : ℝ, ∀ᶠ i in (F : Filter ι), ∀ x ∈ K,
      x ∈ D i ∧ (slopes (D i) (v i) x).Nonempty ∧ ∀ y ∈ slopes (D i) (v i) x, ‖y‖ ≤ M)
    (hm : ∀ K : Set E, IsCompact K → ∀ᶠ i in (F : Filter ι),
      ∀ B ⊆ K, MeasurableSet B → μ (slopeImage (D i) (v i) B) ≤ ν B)
    (ha : IsCompact A) :
    Tendsto (fun i => μ (slopeImage (D i) (v i) A)) (F : Filter ι)
      (𝓝 (μ (slopeImage univ u A))) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨t,hrt,ht'⟩ := exists_between hr
    obtain ⟨O,hO,ho,_,hsmall⟩ := ha.measurableSet.exists_isOpen_sdiff_lt
      (μ:=ν) ha.measure_lt_top.ne (tsub_pos_of_lt hrt).ne'
    obtain ⟨K,hk,_,hak,hko⟩ := exists_compact_closed_between ha ho hO
    obtain ⟨L,hl,hlt,hu⟩ := compact_unique_ranks hc hk ha (hak.trans interior_subset) ht'
    obtain ⟨M,hM⟩ := hb K hk
    have hne : K.Nonempty := by
      obtain ⟨_,x,hx,_⟩ := nonempty_of_measure_ne_zero (ne_of_gt (bot_le.trans_lt hr))
      exact ⟨x,interior_subset (hak hx)⟩
    have hcov : ∀ᶠ i in (F : Filter ι), L ⊆ slopeImage (D i) (v i) K := by
      refine compact_rank_coverage F ht hk hne hl
        (fun y hy x hx hp => hak (hu y hy x hx hp)) (M:=M) ?_
      filter_upwards [hv,hM] with i hi hi'
      have hs : K ⊆ D i := fun x hx => (hi' x hx).1
      refine ⟨hi.1,(hi.1.continuousOn hi.2).mono hs,hs,?_⟩
      intro x hx
      obtain ⟨_,⟨y,hy⟩,h⟩ := hi' x hx
      exact ⟨y,hy,h y hy⟩
    filter_upwards [hcov,hm K hk] with i hi hi'
    have hsub : L ⊆ slopeImage (D i) (v i) A ∪ slopeImage (D i) (v i) (K \ A) := by
      intro y hy
      obtain ⟨x,hx,hp⟩ := hi hy
      by_cases h : x ∈ A
      · exact Or.inl ⟨x,h,hp⟩
      exact Or.inr ⟨x,⟨hx,h⟩,hp⟩
    by_contra! h
    have h1 := hi' (K \ A) sdiff_subset (hk.measurableSet.diff ha.measurableSet)
    have h2 := h1.trans ((measure_mono (show K \ A ⊆ O \ A from fun _ h => ⟨hko h.1,h.2⟩)).trans hsmall.le)
    exact hlt.not_ge (((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add h h2).trans_eq (add_tsub_cancel_of_le hrt.le)))
  intro r hr
  obtain ⟨O,hO,ho,hsmall⟩ := Set.exists_isOpen_lt_of_lt _ _ hr
  obtain ⟨M,hM⟩ := hb A ha
  have hd (z : E) : ∀ᶠ i in (F : Filter ι), z ∈ D i :=
    (hb {z} isCompact_singleton).choose_spec.mono fun _ hi => (hi z rfl).1
  exact (slope_image_eventually_subset F ht hd ha hM ho hO).mono fun _ hi =>
    (measure_mono hi).trans_lt hsmall
end P21481
