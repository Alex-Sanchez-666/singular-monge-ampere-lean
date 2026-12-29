import P21481.BoundaryCapGeometry
import P21481.BoundaryCapMass
import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem forward_ball_upper (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {e y : E} (he : ‖e‖ = 1) (hs : e ∈ slopes univ (dualBall u) y)
    {a : ℝ} (ha : 0 < a) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      (rankLaw μ).map (gradient u) (ball (y+a • e) (a*r)) ≤
        ENNReal.ofReal (C*r^(Module.finrank ℝ E+1)) := by
  obtain ⟨C,δ,hC,hδ,H⟩ := boundary_cap_mass μ he
  refine ⟨C,δ,hC,hδ,?_⟩
  intro r hr hr'
  let S := {x : E | ‖x-e‖ ≤ 2*r} ∩ {x : E | |⟪e,x-e⟫| ≤ 2*r^2}
  have hm : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    exact (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)).abs
      continuous_const).measurableSet
  rw [Measure.map_apply (gradient_measurable u) measurableSet_ball]
  apply le_trans _ (H r hr hr' S hm (fun _ h => h))
  apply measure_mono_ae
  filter_upwards [gradient_selection μ hc,
    show ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 from ae_restrict_mem measurableSet_ball] with x hx hx' hb
  exact boundary_cap_geometry hc he hs ha hr hx' hx hb
end P21481
