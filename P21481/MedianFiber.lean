import P21481.ContactRigidity
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem boundary_output (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {m : E} (hm : slopes (ball 0 1) u 0 = {m})
    {x : E} (hx : x ∈ ball (0:E) 1)
    {y : E} (hy : y ∈ slopes (ball 0 1) u x) (hout : y ∉ X) :
    y = m ∧ x ∈ outerNormals X m := by
  have hd := dense_slopes_of_law (gradient_measurable u) (gradient_selection μ hc) hfull
  have hcl := slopes_in_closure hc hd hX hx hy
  have hne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hcl
    exact hcl
  have h : x ∈ slopes (closure X) (dualBall u) y := fun z _ => dualBall_slope hc hx hy z trivial
  obtain ⟨n,hn,hn0⟩ := boundary_normal ho hX hne hout
  have hpair : (slopes (closure X) (dualBall u) y).Nontrivial :=
    ⟨x,h,x+n,boundary_contact_ray h hn,by intro he; exact hn0 (add_left_cancel (show x+n = x+0 by rw [add_zero]; exact he.symm))⟩
  obtain ⟨he,heq⟩ := contact_rigidity hc hlaw ho hX hfull hb rock hm hcl ⟨x,hx,h⟩ hpair
  exact ⟨he,heq ▸ h⟩

theorem median_fiber (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {m : E} (hm : slopes (ball 0 1) u 0 = {m})
    {x : E} (hx : x ∈ ball (0:E) 1) :
    m ∈ slopes (ball 0 1) u x ↔ x ∈ outerNormals X m := by
  constructor
  · intro hy
    by_cases h : m ∈ X
    · obtain ⟨w,_,hw⟩ := unique_interior_rank hc hlaw ho hX hfull hb h
      have hx' := dualBall_slope hc hx hy
      have h0 := dualBall_slope hc (mem_ball_self one_pos) (show m ∈ slopes (ball 0 1) u 0 by simp [hm])
      rw [hw,mem_singleton_iff] at hx' h0
      rw [hx'.trans h0.symm]
      intro z _
      simp
    exact (boundary_output hc hlaw ho hX hfull hb rock hm hx hy h).2
  intro hn
  have hd := dense_slopes_of_law (gradient_measurable u) (gradient_selection μ hc) hfull
  exact normal_collapse hc (fun _ hz => slopes_in_closure hc hd hX hz)
    (by simp [hm]) hx hn
end P21481
