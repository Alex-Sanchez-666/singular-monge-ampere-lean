import P21481.ClosedEpigraphDualBound
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem full_epigraph_section {G : E → ℝ} (hc : ConvexOn ℝ univ G)
    (hf : FiniteConjugate univ G) (v : ℝ) :
    {z | (z,v) ∈ closure {p : E × ℝ | p.1 ∈ (univ : Set E) ∧ G p.1 ≤ p.2}} =
      sectionAt univ (openConjugate univ G) v := by
  ext y
  constructor
  · intro hy x _
    linarith [closed_epigraph_dual_bound hf (y:=y) (u:=v) hy x]
  intro hy
  obtain ⟨x,hx⟩ := slopes_nonempty isOpen_univ hc (mem_univ y)
  have ht := hy x (mem_univ x)
  rw [(open_conjugate_pair hf (mem_univ y) hx).1] at ht
  exact subset_closure (show (y,v) ∈ {p : E × ℝ | p.1 ∈ (univ : Set E) ∧ G p.1 ≤ p.2}
    from ⟨mem_univ _,show G y ≤ v by linarith⟩)

end P21481
