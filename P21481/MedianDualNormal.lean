import P21481.RangeTopology
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem median_dual_normal
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u)  (hm : slopes (ball 0 1) u 0 = {gradient u 0})
    (hcl : gradient u 0 ∈ closure X) :
    slopes univ (dualBall u) (gradient u 0) ⊆ outerNormals X (gradient u 0) := by
  intro z hz
  by_cases h : z = 0
  · intro y _
    simp [h]
  have h0 : (0:E) ∈ slopes (closure X) (dualBall u) (gradient u 0) :=
    fun y _ => dualBall_slope hc (mem_ball_self one_pos)
      (show gradient u 0 ∈ slopes (ball 0 1) u 0 by rw [hm]; exact mem_singleton _) y trivial
  have hz' : z ∈ slopes (closure X) (dualBall u) (gradient u 0) := fun y _ => hz y trivial
  have he := (contact_rigidity hc hlaw ho hX hfull hb rock hm hcl
    ⟨0,mem_ball_self one_pos,h0⟩ ⟨z,hz',0,h0,h⟩).2
  exact he ▸ hz'
end P21481
