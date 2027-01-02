import P21481.SectionPushLimit
import P21481.SectionTestOrder
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D K A U : Set E} {u : E → ℝ}

variable (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : ℕ → Set E} {v : ℕ → E → ℝ} {α β : Measure E}
    [IsLocallyFiniteMeasure α] [IsLocallyFiniteMeasure β]

theorem section_limit_local_order (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hopen : ∀ i, IsOpen (S i)) (hv : ∀ i, ConvexOn ℝ (S i) (v i))
    (ht : ∀ L ⊆ D, IsCompact L →
      (∀ᶠ i in atTop, L ⊆ S i) ∧ TendstoUniformlyOn v u atTop L)
    (hm : ∀ i B, B ⊆ S i → MeasurableSet B →
      α B ≤ μ (slopeImage (S i) (v i) B) ∧ μ (slopeImage (S i) (v i) B) ≤ β B)
    (hs : K ⊆ D) (hk : IsCompact K) (ha : A ⊆ K) (hb : MeasurableSet A) :
    α A ≤ μ (slopeImage D u A) ∧ μ (slopeImage D u A) ≤ β A := by
  rcases K.eq_empty_or_nonempty with h|hne
  · have he : A = ∅ := subset_empty_iff.mp (ha.trans h.subset)
    simp [he,slopeImage]
  obtain ⟨L,hl,_,hkl,hld⟩ := exists_compact_closed_between hk ho hs
  obtain ⟨T,hT,_,hlt,htd⟩ := exists_compact_closed_between hl ho hld
  obtain ⟨he,hu⟩ := ht T htd hT
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hi (i : ℕ) := hN (N+i) (Nat.le_add_right _ _)
  have htail : TendstoUniformlyOn (fun i => v (N+i)) u atTop T := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    exact eventually_atTop.mpr ⟨n,fun i h => hn (N+i) (by omega)⟩
  obtain ⟨σ,ρ,hlim,hfin,heq,heq'⟩ := section_push_limit μ hT
    (hne.mono ((hkl.trans interior_subset).trans (hlt.trans interior_subset)))
    hl hlt (fun i => ((hv (N+i)).continuousOn (hopen _)).mono (hi i))
    ((hc.continuousOn ho).mono htd) htail
  have horder : ∀ᶠ i in atTop, ∀ B ⊆ interior L, MeasurableSet B → α B ≤ σ i B ∧ σ i B ≤ β B := by
    filter_upwards [heq'] with i h
    intro B hB hB'
    have hs' := hB.trans interior_subset
    rw [h B hs' hB',slopeImage_restrict (hv _) (hi i) (hs'.trans hlt)]
    exact hm _ B (hs'.trans ((hlt.trans interior_subset).trans (hi i))) hB'
  have ca : CompactTestLimit (fun _ => α) α := fun _ _ _ _ => tendsto_const_nhds
  have cb : CompactTestLimit (fun _ => β) β := fun _ _ _ _ => tendsto_const_nhds
  have hA := ha.trans hkl
  rw [← slopeImage_restrict hc htd ((hA.trans interior_subset).trans hlt),
    ← heq A (hA.trans interior_subset) hb]
  exact ⟨section_test_order ca hlim isOpen_interior
    (horder.mono fun _ h B hB hB' => (h B hB hB').1) hA hb,
    section_test_order hlim cb isOpen_interior
    (horder.mono fun _ h B hB hB' => (h B hB hB').2) hA hb⟩
end P21481
