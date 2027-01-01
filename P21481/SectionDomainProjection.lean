import P21481.SectionDomain
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace

/- In ambient coordinates the closed union of physical sections is the closure
of the image of the open height domain. -/
omit [FiniteDimensional ℝ E] in
theorem sectionDomain_projection {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (B : ℝ → NonemptyCompacts E) (P : E → E) (hp : Continuous P)
    (hc : ∀ v > 0, Convex ℝ (B v : Set E))
    (hi : ∀ v > 0, (interior (B v : Set E)).Nonempty)
    (he : ∀ v : Ioi (0:ℝ), (C v : Set E) = P '' (B v.val : Set E)) :
    sectionDomain C = closure (P '' heightDomain B) := by
  apply Subset.antisymm
  · apply (sectionDomain_subset_iff isClosed_closure).mpr
    intro v
    rw [he]
    rintro _ ⟨x,hx,rfl⟩
    have h : x ∈ closure (interior (B v.val : Set E)) := by
      rw [(hc _ v.property).closure_interior_eq_closure_of_nonempty_interior (hi _ v.property)]
      exact subset_closure hx
    have hs : interior (B v.val : Set E) ⊆ P ⁻¹' closure (P '' heightDomain B) :=
      fun y hy => subset_closure ⟨y,⟨v.val,v.property,hy⟩,rfl⟩
    exact closure_minimal hs (isClosed_closure.preimage hp) h
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x,⟨v,hv,hx⟩,rfl⟩
  apply subset_closure
  refine mem_iUnion.mpr ⟨⟨v,hv⟩,?_⟩
  rw [he]
  exact ⟨x,interior_subset hx,rfl⟩

end P21481
