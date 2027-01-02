import P21481.CommonSlopeClosure
import P21481.CommonSlopeMesh
import P21481.RankGradientUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem common_slope_value_le (p : E → E)
    (hu : ∀ y ∈ ball (0:E) 1, p y ∈ slopes (ball 0 1) u y)
    (hv : ∀ y ∈ ball (0:E) 1, p y ∈ slopes (ball 0 1) v y)
    {x : E} (hx : x ∈ ball (0:E) 1) :
    u x - u 0 ≤ v x - v 0 := by
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((⟪p x,x⟫ - ⟪p 0,x⟫) / ((u x - u 0) - (v x - v 0))))
  have hn' : 0 < n := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn)
  exact (not_lt_of_ge (common_slope_mesh p hu hv hx n hn'))
    ((div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn))

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem rank_potential_difference (hu : ConvexOn ℝ (ball (0:E) 1) u)
    (hv : ConvexOn ℝ (ball (0:E) 1) v)
    (hl : (rankLaw μ).map (gradient u) = (rankLaw μ).map (gradient v)) :
    ∀ x ∈ ball (0:E) 1, u x - u 0 = v x - v 0 := by
  have he := rank_gradient_unique μ hu hv hl
  choose! p hp hq using fun x (hx : x ∈ ball (0:E) 1) => common_slope_closure μ hu hv he hx
  intro x hx
  exact le_antisymm (common_slope_value_le p hp hq hx) (common_slope_value_le p hq hp hx)

/-- The uniqueness part of the transport statement preceding Theorem 1.3.
Only values in the open unit ball are determined by the law. -/
theorem rank_potential_unique (hu : ConvexOn ℝ (ball (0:E) 1) u)
    (hv : ConvexOn ℝ (ball (0:E) 1) v) (u0 : u 0 = 0) (v0 : v 0 = 0)
    {P : Measure E} (hU : (rankLaw μ).map (gradient u) = P)
    (hV : (rankLaw μ).map (gradient v) = P) :
    EqOn u v (ball (0:E) 1) := by
  intro x hx
  simpa only [u0,v0,sub_zero] using rank_potential_difference μ hu hv (hU.trans hV.symm) x hx
end P21481
