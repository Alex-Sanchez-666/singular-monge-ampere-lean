import P21481.SectionDomainRebase
import P21481.MinimalDomainCone
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

omit [FiniteDimensional ℝ E] in
theorem compact_family_has_cone {K : Set C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hk : IsCompact K) (hc : ∀ C ∈ K, Convex ℝ (sectionDomain C))
    (hu : ∀ C ∈ K, ¬ Bornology.IsBounded (sectionDomain C))
    (hz : ∀ C ∈ K, ∀ v, (0:E) ∈ (C v : Set E))
    (hb : ∀ C ∈ K, ∀ h : Ioi (0:ℝ), 1 ≤ diam (C h : Set E) →
      ∃ B ∈ K, ∀ v : Ioi (0:ℝ), (B v : Set E) =
        (diam (C h : Set E))⁻¹ • (C ⟨h.val*v.val,mul_pos (show 0 < h.val from h.property) (show 0 < v.val from v.property)⟩ : Set E))
    {A : C(Ioi (0:ℝ), NonemptyCompacts E)} (ha : A ∈ K) :
    ∃ C ∈ K, sectionDomain C ⊆ sectionDomain A ∧
      ∀ t : ℝ, 0 < t → ∀ z ∈ sectionDomain C, t • z ∈ sectionDomain C := by
  have hcl (C : C(Ioi (0:ℝ), NonemptyCompacts E)) (_ : C ∈ K) :
      IsClosed {B | B ∈ K ∧ sectionDomain B ⊆ sectionDomain C} :=
    hk.isClosed.inter (sectionDomain_constraint (show IsClosed (sectionDomain C) from isClosed_closure))
  obtain ⟨C,hC,hsub,hmin⟩ := minimal_compact_domain hk sectionDomain hcl ha
  refine ⟨C,hC,hsub,minimal_domain_cone sectionDomain hmin (hc C hC) ?_ ?_⟩
  · exact subset_closure (mem_iUnion.mpr ⟨⟨1,show (0:ℝ) < 1 from one_pos⟩,hz C hC _⟩)
  intro t
  obtain ⟨h,hh⟩ := sectionDomain_large_diam (hu C hC) (hz C hC) (max 1 t)
  obtain ⟨h1,ht⟩ := max_le_iff.mp hh
  obtain ⟨B,hB,he⟩ := hb C hC h h1
  exact ⟨_,h1,ht,B,hB,sectionDomain_rebase h (zero_lt_one.trans_le h1) he⟩

end P21481
