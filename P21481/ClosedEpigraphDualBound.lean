import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem closed_epigraph_dual_bound {D : Set E} {G : E → ℝ} (hf : FiniteConjugate D G)
    {y : E} {u : ℝ} (hy : (y,u) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2})
    (x : E) : ⟪y,x⟫ - u ≤ openConjugate D G x := by
  have hs : closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} ⊆
      {p : E × ℝ | ⟪p.1,x⟫ - p.2 ≤ openConjugate D G x} := by
    apply closure_minimal _ (isClosed_le
      ((continuous_fst.inner continuous_const).sub continuous_snd) continuous_const)
    exact fun p hp => (sub_le_sub_left hp.2 _).trans (open_conjugate_lower hf x hp.1)
  exact hs hy

end P21481
