import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem compact_diam_continuous :
    Continuous (fun K : NonemptyCompacts E => diam (K : Set E)) := by
  have h (K L : NonemptyCompacts E) : diam (K:Set E) ≤ diam (L:Set E) + 2*dist K L := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨z,hz,hd⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
    obtain ⟨w,hw,he⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty y
    have hxz : dist x z ≤ dist K L := by
      rw [← hd, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem hx (edist_ne_top K L)
    have hyw : dist y w ≤ dist K L := by
      rw [← he, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem hy (edist_ne_top K L)
    linarith [dist_triangle x z y, dist_triangle z w y,
      dist_le_diam_of_mem L.isCompact.isBounded hz hw, dist_comm y w]
  refine Metric.continuous_iff.mpr ?_
  intro K ε hε
  refine ⟨ε/2, by positivity, ?_⟩
  intro L hL
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h K L,h L K,dist_comm K L]

end P21481
