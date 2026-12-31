import P21481.DirectionalDrop
import P21481.DepthDropIntegral
import P21481.AeDiffConvexInterior
import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem directional_integral_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {f : E → ℝ} {v R : ℝ} (hv : 0 ≤ v)
    (ho : IsOpen D) (hc : ConvexOn ℝ D f) (hb : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ v)
    (hs : D ⊆ closedBall (0:E) R) {e : E} (he : ‖e‖ = 1) :
    (∫⁻ x in D, ENNReal.ofReal ⟪gradient f x,e⟫ ∂μ) ≤
      ENNReal.ofReal v * μ (closedBall (0:E) (R+1)) := by
  let F := sectionDepth D f v
  have hm : Measurable F := depth_measurable ho hc v
  have hz (x : E) (hx : R < ‖x‖) : F x = 0 :=
    indicator_of_notMem (show x ∉ D from fun h => hx.not_ge (mem_closedBall_zero_iff.mp (hs h))) _
  let T := fun (n : ℕ) (x : E) => (n:ℝ≥0∞) * depthDrop F ((n:ℝ)⁻¹ • e) x
  have ht (n : ℕ) : Measurable (T n) := by unfold T depthDrop; fun_prop
  have hu (n : ℕ) : (∫⁻ x, T n x ∂μ) ≤ ENNReal.ofReal v * μ (closedBall (0:E) (R+1)) :=
    depth_drop_integral μ hm (depth_bounds hv hb) (depth_convex_levels hv hb hc) hz (chord_step_le he n)
  rw [← lintegral_indicator ho.measurableSet]
  refine le_trans ?_ ((lintegral_liminf_le (u := atTop) (μ := μ) ht).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [ae_diff_convex_interior μ hc] with x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      have hp := gradient_slope ho hc h (hx (by rwa [ho.interior_eq]))
      simpa only [liminf_const] using (liminf_le_liminf (directional_drop_le ho h hp e v))
    rw [indicator_of_notMem h]
    exact bot_le
  simpa only [liminf_const] using (liminf_le_liminf (Eventually.of_forall (f := atTop) hu))

end P21481
