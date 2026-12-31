import P21481.DepthDropSum
import P21481.TranslatedSumIntegral
import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem depth_drop_integral (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} {v R : ℝ}
    (hm : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ v)
    (hc : ∀ t, Convex ℝ {x | t ≤ f x}) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {n : ℕ} {h : E} (hh : n * ‖h‖ ≤ 1) :
    (∫⁻ x, n * depthDrop f h x ∂μ) ≤ ENNReal.ofReal v * μ (closedBall (0:E) (R+1)) := by
  have hd : Measurable (depthDrop f h) := by unfold depthDrop; fun_prop
  rw [lintegral_const_mul _ hd,← translated_sum_integral μ hd h n,
    ← setLIntegral_const,← lintegral_indicator measurableSet_closedBall]
  exact lintegral_mono (depth_drop_sum hb hc hs hh)

end P21481
