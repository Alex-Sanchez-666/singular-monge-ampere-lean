import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def bodyImage (L : E →L[ℝ] E) (K : NonemptyCompacts E) :=
  K.map L L.continuous

theorem image_diameter_pos (Q : E →L[ℝ] E) (hq : ‖Q‖ = 1)
    (K : NonemptyCompacts E) (hi : (interior (K:Set E)).Nonempty) :
    0 < diam (bodyImage Q K : Set E) := by
  obtain ⟨a,ha⟩ := hi
  by_contra! h
  have hz : Q = 0 := by
    ext x
    have hc : Continuous (fun t : ℝ => a + t • x) := by fun_prop
    have ht : Tendsto (fun t : ℝ => a + t • x) (𝓝[>] 0) (𝓝 a) := by
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    obtain ⟨t,ht0,htx⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp ha))).exists
    have he : Q (a + t • x) = Q a := dist_le_zero.mp (le_trans
      (dist_le_diam_of_mem (bodyImage Q K).isCompact.isBounded
        ⟨_,htx,rfl⟩ ⟨_,interior_subset ha,rfl⟩) h)
    rw [map_add,map_smul,add_eq_left,smul_eq_zero] at he
    exact he.resolve_left (ne_of_gt ht0)
  simp [hz] at hq

end P21481
