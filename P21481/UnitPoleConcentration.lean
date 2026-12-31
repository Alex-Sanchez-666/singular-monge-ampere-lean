import P21481.RankOneConcentration
import P21481.UnitProjection
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem unit_pole_concentration (hd : 1 < Module.finrank ℝ E)
    (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    (hrank : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1) :
    ∃ e : E, ‖e‖ = 1 ∧ (∀ x, ⟪e,Q x⟫ • e = Q x) ∧
      ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop,
        unitProjection μ (D n) {x | ‖x‖ < 1 ∧ δ < ‖x - ⟪e,x⟫ • e‖} ≤ ENNReal.ofReal ε := by
  obtain ⟨e,he,hq,h⟩ := rank_one_concentration μ hd D Q hD hrank
  refine ⟨e,he,hq,?_⟩
  intro δ ε hδ hε
  filter_upwards [h δ ε hδ hε] with i hi
  exact unit_projection_small μ (D i) _ hi
end P21481
