import P21481.NestedLimitSections
import P21481.EventualBodyMembership
import P21481.EntireDual
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def heightDomain (B : ℝ → NonemptyCompacts E) : Set E :=
  {y | ∃ v : ℝ, 0 < v ∧ y ∈ interior (B v : Set E)}

noncomputable def limitHeight (B : ℝ → NonemptyCompacts E) (y : E) :=
  sInf {v : ℝ | 0 < v ∧ y ∈ (B v : Set E)}

theorem entireDual_bounds {u : E → ℝ} (h0 : u 0 = 0) {y : E} {v : ℝ}
    (hy : y ∈ sectionAt univ u v) :
    0 ≤ entireDual u y ∧ entireDual u y ≤ v ∧ y ∈ sectionAt univ u (entireDual u y) := by
  refine ⟨?_,ciSup_le fun x => hy x (mem_univ _),fun x _ => entireDual_lower hy x⟩
  simpa only [inner_zero_right,h0,sub_zero] using entireDual_lower hy 0

omit [InnerProductSpace ℝ E] in
theorem heightDomain_open (B : ℝ → NonemptyCompacts E) : IsOpen (heightDomain B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨v,hv,hy⟩
  exact mem_of_superset (isOpen_interior.mem_nhds hy) fun z hz => ⟨v,hv,hz⟩

end P21481
