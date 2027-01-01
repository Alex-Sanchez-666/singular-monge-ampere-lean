import P21481.LateFamilyRebase
import P21481.LateFamilyUnitDiameter
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ}

/-- The other members may have more long axes. A minimal closed domain
inside this member can have no more long axes than the member itself. -/
theorem least_dimension_fills_space {A : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (ha : A ∈ lateFamily U s) (W : Submodule ℝ E)
    (hd : ∀ B ∈ lateFamily U s, ∃ m : ℕ, Module.finrank ℝ W ≤ m ∧ LongDomain m (sectionDomain B))
    {O : Set W} (ho : IsOpen O) (hn : O.Nonempty) (hc : Convex ℝ O)
    (he : sectionDomain A = closure (W.subtype '' O)) : O = univ := by
  have hconv (B) (hB : B ∈ lateFamily U s) : Convex ℝ (sectionDomain B) := by
    obtain ⟨_,_,h⟩ := hd B hB
    exact h.1
  have hu (B) (hB : B ∈ lateFamily U s) : ¬ Bornology.IsBounded (sectionDomain B) := by
    obtain ⟨_,_,h⟩ := hd B hB
    exact h.2.1
  obtain ⟨C,hC,hsub,hcone⟩ := compact_family_has_cone (lateFamily_compact U s)
    hconv hu (fun _ h => lateFamily_zero h)
    (fun _ h t ht => lateFamily_rebase h t (zero_lt_one.trans_le ht)) ha
  obtain ⟨m,hk,_,_,V,hV,_,hfull⟩ := hd C hC
  have ht : (V : Set E) ⊆ closure (W.subtype '' O) := by
    rw [← he]
    exact (hfull hcone).trans hsub
  have him : W.subtype '' O ⊆ (W : Set E) := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hvw : V ≤ W := ht.trans (closure_minimal him W.closed_of_finiteDimensional)
  have heq := Submodule.eq_of_le_of_finrank_le hvw (hk.trans_eq hV.symm)
  have hcl : closure (W.subtype '' O) = W.subtype '' closure O :=
    W.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.closure_image_eq O
  rw [heq,hcl] at ht
  have hdense : closure O = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x.property
    exact (show y = x from Subtype.ext hxy) ▸ hy
  have h := hc.interior_closure_eq_interior_of_nonempty_interior
    (show (interior O).Nonempty by rwa [ho.interior_eq])
  rw [hdense,interior_univ,ho.interior_eq] at h
  exact h.symm

end P21481
