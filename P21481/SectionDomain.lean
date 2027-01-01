import Mathlib.Topology.Sets.VietorisTopology
import P21481.PhysicalLimit
import P21481.ConeReflection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

def sectionDomain (C : C(Ioi (0:ℝ), NonemptyCompacts E)) : Set E :=
  closure (⋃ v, (C v : Set E))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem sectionDomain_subset_iff {C : C(Ioi (0:ℝ), NonemptyCompacts E)}
    {D : Set E} (hd : IsClosed D) :
    sectionDomain C ⊆ D ↔ ∀ v, (C v : Set E) ⊆ D := by
  rw [sectionDomain,hd.closure_subset_iff,iUnion_subset_iff]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem sectionDomain_constraint {D : Set E} (hd : IsClosed D) :
    IsClosed {C : C(Ioi (0:ℝ), NonemptyCompacts E) | sectionDomain C ⊆ D} := by
  have h (v : Ioi (0:ℝ)) :
      IsClosed {C : C(Ioi (0:ℝ), NonemptyCompacts E) | (C v : Set E) ⊆ D} :=
    (NonemptyCompacts.isClosed_subsets_of_isClosed hd).preimage
      (continuous_eval_const v)
  convert isClosed_iInter h using 1
  ext C
  simp only [mem_ofPred_eq,mem_iInter,sectionDomain_subset_iff hd]

end P21481
