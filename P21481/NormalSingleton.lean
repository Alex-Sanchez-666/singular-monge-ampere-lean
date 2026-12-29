import P21481.NormalCollapse
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

theorem normal_singleton (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hX : ∀ z ∈ ball (0:E) 1, slopes (ball 0 1) u z ⊆ closure X)
    {m : E} (hm : slopes (ball 0 1) u 0 = {m}) (hx : x ∈ ball (0:E) 1)
    (hn : x ∈ outerNormals X m) : slopes (ball 0 1) u x = {m} := by
  have hp := normal_collapse hc hX (show m ∈ slopes (ball 0 1) u 0 by simp [hm]) hx hn
  apply Set.Subset.antisymm _ (singleton_subset_iff.mpr hp)
  intro p h
  have hs : closure X ⊆ {y | ⟪x,y-m⟫ ≤ 0} :=
    closure_minimal (fun y hy => hn y hy)
      (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  have ht : ⟪x,p-m⟫ ≤ 0 := hs (hX x hx h)
  rw [real_inner_comm,inner_sub_left] at ht
  rw [← hm]
  intro z hz
  have h0 : m ∈ slopes (ball 0 1) u 0 := by simp [hm]
  have hh := h0 x hx
  have hk := h z hz
  rw [sub_zero] at hh ⊢
  rw [inner_sub_right] at hk
  linarith
end P21481
