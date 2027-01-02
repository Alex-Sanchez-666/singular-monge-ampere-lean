import P21481.RankPotentialUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Even at ranks where differentiability fails, the full subdifferentials
are independent of the choice of normalized potential. -/
theorem rank_data_unique (hu : ConvexOn ℝ (ball (0:E) 1) u)
    (hv : ConvexOn ℝ (ball (0:E) 1) v) (u0 : u 0 = 0) (v0 : v 0 = 0)
    {P : Measure E} (hU : (rankLaw μ).map (gradient u) = P)
    (hV : (rankLaw μ).map (gradient v) = P) :
    EqOn u v (ball (0:E) 1) ∧
    EqOn (slopes (ball 0 1) u) (slopes (ball 0 1) v) (ball (0:E) 1) ∧
    dualBall u = dualBall v ∧
    ∀ᵐ x ∂μ, x ∈ ball (0:E) 1 → gradient u x = gradient v x := by
  have he := rank_potential_unique μ hu hv u0 v0 hU hV
  refine ⟨he,?_,?_,?_⟩
  · intro x hx
    ext p
    constructor
    · intro h y hy
      rw [← he hx,← he hy]
      exact h y hy
    intro h y hy
    rw [he hx,he hy]
    exact h y hy
  · funext y
    unfold dualBall
    exact iSup_congr fun z => by rw [he z.property]
  apply (haar_ac_radial μ).ae_le
  exact ae_imp_of_ae_restrict (rank_gradient_unique μ hu hv (hU.trans hV.symm))
end P21481
