import P21481.FiberLift
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {d : ℕ}

theorem short_lifts (v : OrthonormalBasis (Fin d) ℝ E) (a : Fin d)
    {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K)
    (hz : (0:E) ∈ K) {M : ℝ} (hm : 0 < M)
    (hb : ∀ w ∈ shortSpace v a.val, w ∈ K → ‖w‖ ≤ M) :
    ∃ r s : Fin d → E,
      (∀ i ∈ Finset.Ici a, ∀ w ∈ shortSpace v a.val, ⟪w,r i⟫ = ⟪w,v i⟫) ∧
      (∀ i ∈ Finset.Ici a, ∀ w ∈ shortSpace v a.val, ⟪w,s i⟫ = ⟪w,-v i⟫) ∧
      (∀ y ∈ K, ∀ i ∈ Finset.Ici a, ⟪y,r i⟫ ≤ 2*M) ∧
      (∀ y ∈ K, ∀ i ∈ Finset.Ici a, ⟪y,s i⟫ ≤ 2*M) := by
  let F := shortSpace v a.val
  have h (i : Fin d) : ∃ r s : E, i ∈ Finset.Ici a →
      (∀ w ∈ F, ⟪w,r⟫ = ⟪w,v i⟫) ∧ (∀ w ∈ F, ⟪w,s⟫ = ⟪w,-v i⟫) ∧
      (∀ y ∈ K, ⟪y,r⟫ ≤ 2*M) ∧ (∀ y ∈ K, ⟪y,s⟫ ≤ 2*M) := by
    by_cases hi : i ∈ Finset.Ici a
    · have hfi : v i ∈ F := short_axis_mem v (show a ≤ i from Finset.mem_Ici.mp hi)
      obtain ⟨r,hr,hr'⟩ := fiber_lift hk hc hz F hm hb hfi (v.norm_eq_one i)
      obtain ⟨s,hs,hs'⟩ := fiber_lift hk hc hz F hm hb (F.neg_mem hfi) (by simp)
      exact ⟨r,s,fun _ => ⟨hr,hs,hr',hs'⟩⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose r s H using h
  exact ⟨r,s,fun i hi => (H i hi).1,fun i hi => (H i hi).2.1,
    fun y hy i hi => (H i hi).2.2.1 y hy,fun y hy i hi => (H i hi).2.2.2 y hy⟩
end P21481
