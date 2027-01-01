import P21481.VolumeFactor
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem half_section_secant {D S : Set E} {u : E → ℝ} {h : ℝ}
    (hs : S ⊆ D) (hc : Convex ℝ S) (hz : (0:E) ∈ S)
    (hn : ∀ x ∈ D, 0 ≤ u x) (hh : ∀ x ∈ S, u x ≤ h)
    {p : E} (hp : p ∈ slopeImage D u ((1/2:ℝ) • S)) :
    ∀ z ∈ closure S, ⟪p,z⟫ ≤ 2*h := by
  obtain ⟨_,⟨x,hx,rfl⟩,hp⟩ := hp
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1/2:ℝ)+1/2 = 1 := by norm_num
  have h2 := hc hx hz h0 h0 h1
  rw [smul_zero,add_zero] at h2
  have hsub : S ⊆ {z | ⟪p,z⟫ ≤ 2*h} := by
    intro z hz'
    have ht := hc hx hz' h0 h0 h1
    have hi := hp _ (hs ht)
    rw [add_sub_cancel_left,real_inner_smul_right] at hi
    change ⟪p,z⟫ ≤ 2*h
    linarith [hn _ (hs h2),hh _ ht]
  exact fun _ h => closure_minimal hsub
    (isClosed_le (continuous_const.inner continuous_id) continuous_const) h

end P21481
