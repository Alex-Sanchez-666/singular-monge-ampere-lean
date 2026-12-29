import P21481.DualPairs
import P21481.NoForwardSupport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem interior_ranks (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {y : E} (hy : y ∈ X) : slopes univ (dualBall u) y ⊆ ball (0:E) 1 := by
  intro e hs
  rw [mem_ball,dist_zero_right]
  apply lt_of_le_of_ne (dual_rank_norm hc hs)
  intro he
  obtain ⟨a,ha,h⟩ := Metric.isOpen_iff.mp ho y hy
  apply no_forward_support hc hlaw ho hX hb he hs (half_pos ha)
  apply subset_closure
  apply h
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (half_pos ha).le,
    he,mul_one]
  exact half_lt_self ha

theorem interior_rank_exists (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {y : E} (hy : y ∈ X) : ∃ x ∈ ball (0:E) 1, y ∈ slopes (ball 0 1) u x := by
  obtain ⟨x,hx⟩ := slopes_nonempty isOpen_univ (dual_convex hc) (mem_univ y)
  have h := interior_ranks hc hlaw ho hX hb hy hx
  exact ⟨x,h,(dual_pair_iff hc h).mp hx⟩
end P21481
