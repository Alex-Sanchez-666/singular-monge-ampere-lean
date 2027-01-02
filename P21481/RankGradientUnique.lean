import P21481.OrderedPushforwardTest
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}

theorem dual_difference_bound (hu : ConvexOn ℝ (ball (0:E) 1) u)
    (hv : ConvexOn ℝ (ball (0:E) 1) v)
    {x p : E} (hx : x ∈ ball (0:E) 1) (hp : p ∈ slopes (ball 0 1) u x) :
    u x - v x ≤ dualBall v p - dualBall u p := by
  have hh : ⟪p,x⟫ - v x ≤ dualBall v p := le_ciSup (dualBall_bddAbove hv p) ⟨x,hx⟩
  rw [dualBall_eq_of_slope hu hx hp]
  linarith

/-- Uniqueness of the rank transport with no moment or density condition on its law. -/
theorem rank_gradient_unique [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hu : ConvexOn ℝ (ball (0:E) 1) u) (hv : ConvexOn ℝ (ball (0:E) 1) v)
    (hl : (rankLaw μ).map (gradient u) = (rankLaw μ).map (gradient v)) :
    gradient u =ᵐ[rankLaw μ] gradient v := by
  have := rankLaw_probability μ
  let D (p : E) := dualBall v p - dualBall u p
  have hd : Continuous D := (dualBall_lipschitz hv).continuous.sub (dualBall_lipschitz hu).continuous
  have hb : ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 := ae_restrict_mem measurableSet_ball
  have he := ordered_pushforward_test (gradient_measurable _) (gradient_measurable _) hl.symm hd (by
    filter_upwards [hb,gradient_selection μ hu,gradient_selection μ hv] with x hx hp hq
    unfold D
    linarith [dual_difference_bound hu hv hx hp,dual_difference_bound hv hu hx hq])
  filter_upwards [hb,gradient_selection μ hu,gradient_selection μ hv,he,
    rank_differentiable_ae μ hv] with x hx hp hq heq hdiff
  symm
  apply gradient_eq_slope isOpen_ball hx hdiff
  intro z hz
  have h1 := dual_difference_bound hv hu hx hq
  have h2 := dualBall_eq_of_slope hu hx hp
  have h3 : ⟪gradient u x,z⟫ - v z ≤ dualBall v (gradient u x) :=
    le_ciSup (dualBall_bddAbove hv _) ⟨z,hz⟩
  unfold D at heq
  rw [inner_sub_right]
  linarith
end P21481
