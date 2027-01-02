import P21481.SectionLimitLocalOrder
import P21481.SectionExhaustOrder
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D K A U : Set E} {u : E → ℝ}

variable (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : ℕ → Set E} {v : ℕ → E → ℝ} {α β : Measure E}
    [IsLocallyFiniteMeasure α] [IsLocallyFiniteMeasure β]

theorem section_limit_order (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hopen : ∀ i, IsOpen (S i)) (hv : ∀ i, ConvexOn ℝ (S i) (v i))
    (ht : ∀ L ⊆ D, IsCompact L →
      (∀ᶠ i in atTop, L ⊆ S i) ∧ TendstoUniformlyOn v u atTop L)
    (hm : ∀ i B, B ⊆ S i → MeasurableSet B →
      α B ≤ μ (slopeImage (S i) (v i) B) ∧ μ (slopeImage (S i) (v i) B) ≤ β B)
    (hs : A ⊆ D) (ha : MeasurableSet A) :
    α A ≤ μ (slopeImage D u A) ∧ μ (slopeImage D u A) ≤ β A := by
  have hl := fun K hK hk B hB hb => section_limit_local_order μ ho hc hopen hv ht hm
    (K:=K) (A:=B) hK hk hB hb
  have mono : Monotone (slopeImage D u) := by
    intro B C h p
    rintro ⟨x,hx,hp⟩
    exact ⟨x,h hx,hp⟩
  constructor
  · exact section_exhaust_order (F:=fun B => α B) (H:=fun B => μ (slopeImage D u B)) ho
      (fun _ h => h.measure_iUnion) (fun _ _ h => measure_mono (mono h))
      (fun K hK hk B hB hb => (hl K hK hk B hB hb).1) hs ha
  apply section_exhaust_order (F:=fun B => μ (slopeImage D u B)) (H:=fun B => β B) ho _
    (fun _ _ h => measure_mono h) (fun K hK hk B hB hb => (hl K hK hk B hB hb).2) hs ha
  intro B hB
  have he : slopeImage D u (⋃ i, B i) = ⋃ i, slopeImage D u (B i) := by
    apply Subset.antisymm _ (iUnion_subset fun i => mono (subset_iUnion B i))
    rintro p ⟨x,hx,hp⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,x,hi,hp⟩
  rw [he]
  exact (mono.comp hB).measure_iUnion
end P21481
