import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem embedded_limit_rank (W : Submodule ℝ E) {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}
    {A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts W)} {C : C(Ioi (0:ℝ), NonemptyCompacts W)}
    (ha : Tendsto A atTop (𝓝 C))
    (h : ∀ i, ∃ Y ∈ lateFamily U s, ∀ v, (Y v : Set E) = W.subtype '' (A i v : Set W)) :
    ∃ Y ∈ lateFamily U s, longDimension Y ≤ longDimension C := by
  choose Y hy he using h
  let _ : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨Z,hz,φ,hφ,ht⟩ := (lateFamily_compact U s).tendsto_subseq hy
  refine ⟨Z,hz,?_⟩
  let V := Submodule.span ℝ (sectionDomain C)
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    (Submodule.finrank_map_le W.subtype V)
  apply (sectionDomain_subset_iff (V.map W.subtype).closed_of_finiteDimensional).mpr
  intro v
  let L := fun K : NonemptyCompacts W => K.map W.subtype W.subtypeL.continuous
  have hl : Continuous L := Continuous.nonemptyCompacts_map'
    (g := fun _ : NonemptyCompacts W => W.subtype) continuous_id
    (W.subtypeL.continuous.comp continuous_snd)
  have ht' : Tendsto (fun i => Y (φ i) v) atTop (𝓝 (Z v)) :=
    ((continuous_eval_const v).tendsto Z).comp ht
  have ha' : Tendsto (fun i => L (A i v)) atTop (𝓝 (L (C v))) :=
    ((hl.comp (continuous_eval_const v)).tendsto C).comp ha
  have eq : Z v = L (C v) := tendsto_nhds_unique ht'
    ((ha'.comp hφ.tendsto_atTop).congr fun i => NonemptyCompacts.ext (he (φ i) v).symm)
  rw [eq]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,Submodule.subset_span (subset_closure (mem_iUnion.mpr ⟨v,hx⟩)),rfl⟩

end P21481
