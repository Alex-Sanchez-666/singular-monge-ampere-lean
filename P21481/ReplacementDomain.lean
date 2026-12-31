import P21481.ZeroBoundaryConvex
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem replacement_domain [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}
    (hd : IsOpen D) (hc : ConvexOn ℝ D u)
    (hi : closure {x ∈ D | u x < 0} ⊆ D) :
    let S := {x ∈ D | u x < 0}
    IsOpen S ∧ Convex ℝ S ∧ ZeroBoundaryConvex S u := by
  intro S
  have hcont := hc.continuousOn hd
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (hd.mem_nhds hx.1) ((hcont.continuousAt (hd.mem_nhds hx.1)) (gt_mem_nhds hx.2))
  have hv : Convex ℝ S := hc.convex_lt 0
  refine ⟨ho,hv,hc.subset (fun _ hx => hx.1) hv,hcont.mono hi,?_⟩
  intro x hx
  have hx' := hi hx.1
  have hn : ¬ u x < 0 := fun h => hx.2 (by rw [ho.interior_eq]; exact ⟨hx',h⟩)
  apply le_antisymm _ (le_of_not_gt hn)
  by_contra! h
  have hu := (hcont.continuousAt (hd.mem_nhds hx')).eventually (lt_mem_nhds h)
  obtain ⟨y,hy,hy'⟩ := (mem_closure_iff_nhds.mp hx.1) _ hu
  exact (not_lt_of_ge (le_of_lt hy)) hy'.2

end P21481
