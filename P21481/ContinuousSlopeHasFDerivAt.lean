import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem continuous_slope_hasFDerivAt {f : E → ℝ} {p : E → E} {x : E}
    (hp : ContinuousAt p x) (hs : ∀ᶠ y in 𝓝 x, p y ∈ slopes univ f y) :
    HasFDerivAt f (innerSL ℝ (p x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun v => x + v) (𝓝 (0:E)) (𝓝 x) := by
    simpa only [add_zero] using (show Continuous (fun v : E => x + v) by fun_prop).tendsto 0
  filter_upwards [ht.eventually hs,(hp.tendsto.comp ht).eventually (ball_mem_nhds _ hε)]
    with v hv hb
  have h₁ := hs.self_of_nhds (x+v) (mem_univ _)
  have h₂ := hv x (mem_univ _)
  rw [add_sub_cancel_left] at h₁
  rw [show x - (x+v) = -v by abel,inner_neg_right] at h₂
  have h₃ := (real_inner_le_norm (p (x+v) - p x) v).trans
    (mul_le_mul_of_nonneg_right (show ‖p (x+v) - p x‖ ≤ ε by
      simpa [dist_eq_norm] using (mem_ball.mp hb).le) (norm_nonneg _))
  rw [inner_sub_left] at h₃
  change ‖f (x + v) - f x - ⟪p x,v⟫‖ ≤ ε * ‖v‖
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

end P21481
