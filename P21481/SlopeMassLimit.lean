import P21481.LimitSlopePair
import Mathlib.MeasureTheory.Measure.Regular
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

theorem slope_mass_ultralimit {α : Type*} (F : Ultrafilter α)
    [MeasurableSpace E] (μ : Measure E) [Measure.OuterRegular μ]
    {V : α → Set E} {v : α → E → ℝ}
    (ht : ∀ z, Tendsto (fun i => v i z) (F : Filter α) (𝓝 (u z)))
    (hD : ∀ z, ∀ᶠ i in (F : Filter α), z ∈ V i)
    {A : Set E} (hk : IsCompact A) {M : ℝ}
    (hb : ∀ᶠ i in (F : Filter α), ∀ z ∈ A,
      z ∈ V i ∧ (slopes (V i) (v i) z).Nonempty ∧ ∀ p ∈ slopes (V i) (v i) z, ‖p‖ ≤ M)
    {c : ENNReal} (hl : ∀ᶠ i in (F : Filter α), c ≤ μ (slopeImage (V i) (v i) A)) :
    c ≤ μ (slopeImage univ u A) := by
  by_contra! h
  obtain ⟨O,hO,ho,hsmall⟩ := Set.exists_isOpen_lt_of_lt _ _ h
  have bad (i : α) (hi : c ≤ μ (slopeImage (V i) (v i) A)) :
      ∃ x p : E, x ∈ A ∧ p ∈ slopes (V i) (v i) x ∧ p ∉ O := by
    by_contra! hh
    have hsub : slopeImage (V i) (v i) A ⊆ O := by
      rintro p ⟨x,hx,hp⟩
      exact hh x p hx hp
    exact hsmall.not_ge (hi.trans (measure_mono hsub))
  choose! X P H using bad
  have he : ∀ᶠ i in (F : Filter α), X i ∈ A ∧ X i ∈ V i ∧ P i ∈ slopes (V i) (v i) (X i) ∧
      P i ∈ closedBall (0:E) M ∧ P i ∉ O := by
    filter_upwards [hl,hb] with i hi hi'
    obtain ⟨hx,hp,hout⟩ := H i hi
    obtain ⟨hd,_,hm⟩ := hi' _ hx
    exact ⟨hx,hd,hp,by simpa using hm _ hp,hout⟩
  obtain ⟨x,hx,hxt⟩ := compact_ultralimit F hk (he.mono fun i hi => hi.1)
  obtain ⟨p,_,hpt⟩ := compact_ultralimit F (isCompact_closedBall (0:E) M)
    (he.mono fun i hi => hi.2.2.2.1)
  have hs : p ∈ slopes univ u x := by
    refine limit_slope_pair ht hD hxt hpt (he.mono fun _ h => ⟨h.2.1,h.2.2.1⟩) (M:=M) ?_
    filter_upwards [hb] with i hi
    obtain ⟨_,⟨q,hq⟩,hm⟩ := hi x hx
    exact ⟨q,hq,hm q hq⟩
  obtain ⟨i,hi,hi'⟩ := (he.and (hpt.eventually (ho.mem_nhds (hO ⟨x,hx,hs⟩)))).exists
  exact hi.2.2.2.2 hi'
end P21481
