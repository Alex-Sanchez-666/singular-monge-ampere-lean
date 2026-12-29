import P21481.DualBounds
import P21481.RankFiberCompact
import P21481.MedianFiber
import P21481.FullSupport
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem quantile_singleton (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {m : E} (hm : slopes (ball 0 1) u 0 = {m})
    {x : E} (hx : x ∈ ball (0:E) 1) :
    slopes (ball 0 1) u x = {gradient u x} := by
  have hs : (slopes (ball 0 1) u x).Subsingleton := by
    by_cases hn : x ∈ outerNormals X m
    · have hd := dense_slopes_of_law (gradient_measurable u) (gradient_selection μ hc) hfull
      rw [normal_singleton hc (fun _ hz => slopes_in_closure hc hd hX hz) hm hx hn]
      exact Set.subsingleton_singleton
    have hx0 : x ≠ 0 := by
      intro h
      apply hn
      rw [h]
      intro y _
      simp
    have he : slopes (ball 0 1) u x = {y ∈ univ | x ∈ slopes univ (dualBall u) y} := by
      ext y
      simp only [mem_ofPred_eq,mem_univ,true_and,dual_pair_iff hc hx]
    refine compact_contact_unique μ isOpen_univ (dual_convex hc) (rank_fiber_compact hc hx) he ?_
    intro y hy _
    have hi : y ∈ X := by
      by_contra hout
      exact hn (boundary_output hc hlaw ho hX hfull hb rock hm hx hy hout).2
    obtain ⟨z,_,hz⟩ := unique_interior_rank hc hlaw ho hX hfull hb hi
    have heq := dualBall_slope hc hx hy
    rw [hz,mem_singleton_iff] at heq
    exact dual_local_bounds hc hlaw ho hb hi hx hx0 (by rw [heq,hz])
  obtain ⟨y,hy⟩ := slopes_nonempty isOpen_ball hc hx
  have h := hs.eq_singleton_of_mem hy
  rw [(singleton_at_point isOpen_ball hc hx h).2.1,h]
end P21481
