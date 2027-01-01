import P21481.CompactFamilyHasCone
import P21481.LongDomain
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem compact_family_fills_long_space {K : Set C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hk : IsCompact K) {k : ℕ} (hd : ∀ C ∈ K, LongDomain k (sectionDomain C))
    (hz : ∀ C ∈ K, ∀ v, (0:E) ∈ (C v : Set E))
    (hb : ∀ C ∈ K, ∀ h : Ioi (0:ℝ), 1 ≤ diam (C h : Set E) →
      ∃ B ∈ K, ∀ v : Ioi (0:ℝ), (B v : Set E) =
        (diam (C h : Set E))⁻¹ • (C ⟨h.val*v.val,mul_pos (show 0 < h.val from h.property) (show 0 < v.val from v.property)⟩ : Set E))
    {A : C(Ioi (0:ℝ), NonemptyCompacts E)} (ha : A ∈ K)
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = k)
    {O : Set W} (ho : IsOpen O) (hn : O.Nonempty) (hc : Convex ℝ O)
    (he : sectionDomain A = closure (W.subtype '' O)) : O = univ := by
  obtain ⟨C,hC,hsub,hcone⟩ := compact_family_has_cone hk (fun B h => (hd B h).1)
    (fun B h => (hd B h).2.1) hz hb ha
  obtain ⟨V,hV,_,hfull⟩ := (hd C hC).2.2
  have ht : (V : Set E) ⊆ closure (W.subtype '' O) := by rw [← he]; exact (hfull hcone).trans hsub
  have him : W.subtype '' O ⊆ (W : Set E) := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hvw : V ≤ W := ht.trans (closure_minimal him W.closed_of_finiteDimensional)
  have heq := Submodule.eq_of_le_of_finrank_eq hvw (hV.trans hW.symm)
  have hcl : closure (W.subtype '' O) = W.subtype '' closure O :=
    W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.closure_image_eq O
  rw [heq,hcl] at ht
  have hu : closure O = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x.property
    exact (show y = x from Subtype.ext hxy) ▸ hy
  have h := hc.interior_closure_eq_interior_of_nonempty_interior
    (show (interior O).Nonempty by rwa [ho.interior_eq])
  rw [hu,interior_univ,ho.interior_eq] at h
  exact h.symm

end P21481
