import P21481.BLCostLimit
import P21481.BLExhaustBalls
import P21481.BLEnergy
import P21481.ScalarBrascampLieb
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}
open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The whole-space scalar inequality with a Lipschitz test. The energy
may be infinite and the supplied pointwise left inverse need not come
with a separate measurability hypothesis. -/
theorem scalar_brascamp_lieb_proved : ScalarBrascampLieb μ := by
  intro F g L hf hp hl hi hg hg2
  obtain ⟨K,hK⟩ := hg
  let A (x : E) := ⟪gradient g x,L x (gradient g x)⟫
  have ha (x : E) : 0 ≤ A x := bl_energy_nonneg hf (hp x) (L x) (hl x) _
  apply bl_exhaust_balls μ hf.continuous hK.continuous hi hg2
  intro R hR c hz
  apply bl_of_real_estimate μ hf.continuous hK.continuous ha
  obtain ⟨m,hm,h⟩ := bl_local_lower hf hp R
  apply bl_variance_of_gap_limit μ hf.continuous hK hR hz hm h
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (hK.ae_differentiableAt (μ:=μ))] with x hx hd
  exact bl_cost_limit hf hK hd hR (hp x) (L x) (hl x) hm (h x hx)
end P21481
