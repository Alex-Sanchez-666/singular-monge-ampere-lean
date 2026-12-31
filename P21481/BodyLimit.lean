import Mathlib.Topology.MetricSpace.Closeds
import P21481.Sections
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {D : Set E} {v w R : ℝ}

variable {K : ℕ → NonemptyCompacts E} {S : NonemptyCompacts E}

omit [InnerProductSpace ℝ E] in
theorem body_limit_mem (ht : Tendsto K atTop (𝓝 S)) {p : ℕ → E} {x : E}
    (hp : Tendsto p atTop (𝓝 x)) (hm : ∀ i, p i ∈ K i) : x ∈ S := by
  apply (S.isCompact.isClosed.mem_iff_infDist_zero S.nonempty).mpr
  have hh := NonemptyCompacts.uniformContinuous_infDist.continuous.continuousAt.tendsto.comp
    (hp.prodMk_nhds ht)
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr
    (fun i => (infDist_zero_of_mem (hm i)).symm))

omit [InnerProductSpace ℝ E] in
theorem body_limit_approx (ht : Tendsto K atTop (𝓝 S)) {x : E} (hx : x ∈ S) :
    ∃ p : ℕ → E, (∀ i, p i ∈ K i) ∧ Tendsto p atTop (𝓝 x) := by
  choose p hp he using fun i => (K i).isCompact.exists_infDist_eq_dist (K i).nonempty x
  refine ⟨p,hp,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((NonemptyCompacts.lipschitz_infDist_const x).continuous.tendsto S).comp ht
  change Tendsto (fun i => infDist x (K i)) atTop (𝓝 (infDist x S)) at h
  rw [infDist_zero_of_mem hx] at h
  apply h.congr
  intro i
  rw [dist_comm]
  exact he i

theorem body_limit_convex (ht : Tendsto K atTop (𝓝 S)) (hc : ∀ i, Convex ℝ (K i : Set E)) :
    Convex ℝ (S : Set E) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨p,hp,hp'⟩ := body_limit_approx ht hx
  obtain ⟨q,hq,hq'⟩ := body_limit_approx ht hy
  exact body_limit_mem ht ((hp'.const_smul a).add (hq'.const_smul b))
    (fun i => hc i (hp i) (hq i) ha hb hab)
end P21481
