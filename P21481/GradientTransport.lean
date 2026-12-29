import P21481.RankDifferentiable
import P21481.GradientSlope
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem gradient_selection (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ConvexOn ℝ (ball (0:E) 1) u) :
    ∀ᵐ x ∂rankLaw μ, gradient u x ∈ slopes (ball 0 1) u x := by
  filter_upwards [rank_differentiable_ae μ hc,
    show ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 from ae_restrict_mem measurableSet_ball] with x hd hx
  exact gradient_slope isOpen_ball hc hx hd

theorem gradients_inverse_ae (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hac : (rankLaw μ).map (gradient u) ≪ μ) :
    (∀ᵐ x ∂rankLaw μ, gradient (dualBall u) (gradient u x) = x) ∧
    (∀ᵐ y ∂(rankLaw μ).map (gradient u), gradient u (gradient (dualBall u) y) = y) := by
  have hQ := gradient_measurable u
  have hF := gradient_measurable (dualBall u)
  have hdiff : ∀ᵐ y ∂μ, DifferentiableAt ℝ (dualBall u) y :=
    (dualBall_lipschitz hc).ae_differentiableAt
  have H : ∀ᵐ x ∂rankLaw μ, gradient (dualBall u) (gradient u x) = x := by
    filter_upwards [transport_rank_ae hc hQ hac (gradient_selection μ hc),
      ae_of_ae_map hQ.aemeasurable (hac.ae_le hdiff)] with x hx hd
    exact gradient_eq_slope isOpen_univ (mem_univ _) hd (dualBall_slope hc hx.1 hx.2.1)
  refine ⟨H,?_⟩
  apply (ae_map_iff hQ.aemeasurable (measurableSet_eq_fun (hQ.comp hF) measurable_id)).mpr
  filter_upwards [H] with x hx
  exact congrArg (gradient u) hx

theorem inverse_gradient_law (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hac : (rankLaw μ).map (gradient u) ≪ μ) :
    ((rankLaw μ).map (gradient u)).map (gradient (dualBall u)) = rankLaw μ := by
  rw [Measure.map_map (gradient_measurable _) (gradient_measurable _)]
  exact (Measure.map_congr (show gradient (dualBall u) ∘ gradient u =ᵐ[rankLaw μ] id from
    (gradients_inverse_ae hc hac).1)).trans Measure.map_id
end P21481
