import P21481.ProjectedShell
import P21481.ProjectedLIntegral
import P21481.EllipsoidMass
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem projected_moment_limit (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ᶠ i in atTop, ∀ x, ‖Q x‖ ≤ C * ‖D i x‖)
    (hfin : singularRadialMeasure μ (Q ⁻¹' closedBall 0 C) ≠ ∞) :
    Tendsto (fun i => angularMoment μ (D i:E →ₗ[ℝ] E)) atTop
      (𝓝 ((singularRadialMeasure μ).map Q (ball 0 1))) := by
  let A := ball (0:E) 1
  let f := A.indicator (1 : E → ℝ≥0∞)
  have hc : ∀ᵐ x ∂singularRadialMeasure μ, ContinuousAt f (Q x) := by
    have hn : ∀ᵐ x ∂singularRadialMeasure μ, ‖Q x‖ ≠ 1 := by
      rw [ae_iff]
      simp only [not_not]; exact projected_shell_null μ Q one_pos
    filter_upwards [hn] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · apply (continuousAt_const (y:=(1:ℝ≥0∞))).congr
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h)] with y hy
      exact (indicator_of_mem hy (1 : E → ℝ≥0∞)).symm
    · apply (continuousAt_const (y:=(0:ℝ≥0∞))).congr
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
      exact (indicator_of_notMem (show y ∉ A from fun hh =>
        (mem_ball_zero_iff.mp hh).not_ge (le_of_lt hy)) (1 : E → ℝ≥0∞)).symm
  have hb : ∀ x, f x ≤ 1 := by intro x; simp [f,indicator]; split <;> simp
  have hs : ∀ x, 1 < ‖x‖ → f x = 0 := fun x h =>
    indicator_of_notMem (fun hh => h.not_ge (mem_ball_zero_iff.mp hh).le) _
  have h := projected_lintegral_limit (singularRadialMeasure μ) _ Q hD (R:=1) hC
    ENNReal.one_ne_top hdom (by simpa using hfin) (measurable_one.indicator measurableSet_ball)
    hc hb hs
  have he (i : ℕ) : (singularRadialMeasure μ).map
      (D i).toContinuousLinearEquiv.toContinuousLinearMap A =
      angularMoment μ (D i:E →ₗ[ℝ] E) := by
    rw [Measure.map_apply (D i).toContinuousLinearEquiv.toContinuousLinearMap.continuous.measurable
      measurableSet_ball]
    have heq : (D i).toContinuousLinearEquiv.toContinuousLinearMap ⁻¹' ball (0:E) 1 = {x | ‖D i x‖ < 1} := by
      ext x
      exact mem_ball_zero_iff
    rw [heq]
    rw [radial_ellipsoid μ (D i) one_pos,ENNReal.ofReal_one,one_mul]
  have hi (ν : Measure E) : ∫⁻ x, f x ∂ν = ν A := lintegral_indicator_one measurableSet_ball
  change Tendsto (fun i => ∫⁻ x, f x ∂(singularRadialMeasure μ).map
    (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop
    (𝓝 (∫⁻ x, f x ∂(singularRadialMeasure μ).map Q)) at h
  simp only [hi,he] at h
  exact h
end P21481
