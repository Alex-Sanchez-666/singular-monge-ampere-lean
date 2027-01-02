import P21481.SectionCompactness
import P21481.SectionLimitCompact
import P21481.DirMaximizer
import P21481.LocalAlexandrovLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D K A U : Set E} {u : E → ℝ}

theorem section_exhaust_order {F H : Set E → ℝ≥0∞} (ho : IsOpen D)
    (hF : ∀ B : ℕ → Set E, Monotone B → F (⋃ i, B i) = ⨆ i, F (B i))
    (hH : Monotone H)
    (hl : ∀ K ⊆ D, IsCompact K → ∀ B ⊆ K, MeasurableSet B → F B ≤ H B)
    (hs : A ⊆ D) (ha : MeasurableSet A) : F A ≤ H A := by
  let : LocallyCompactSpace D := ho.locallyCompactSpace
  let K := fun n : ℕ => (Subtype.val : D → E) '' compactCovering D n
  have hk (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering D n).image continuous_subtype_val
  have hd (n : ℕ) : K n ⊆ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  let B := fun i => A ∩ K i
  have hb : Monotone B := fun _ _ h _ hx => ⟨hx.1,image_mono (compactCovering_subset D h) hx.2⟩
  have he : (⋃ i, B i) = A := by
    apply Subset.antisymm (iUnion_subset fun i => inter_subset_left)
    intro x hx
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hs hx⟩ : D)
    exact mem_iUnion.mpr ⟨n,hx,⟨x,hs hx⟩,hn,rfl⟩
  calc
    F A = ⨆ i, F (B i) := by rw [← hF B hb,he]
    _ ≤ H A := iSup_le fun n => (hl _ (hd n) (hk n) (B n) inter_subset_right
      (ha.inter (hk n).measurableSet)).trans (hH inter_subset_left)
end P21481
