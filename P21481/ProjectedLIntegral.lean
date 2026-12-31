import P21481.SingularPolar
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem projected_lintegral_limit (ν : Measure E) (D : ℕ → E →L[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto D atTop (𝓝 Q)) {C R : ℝ} {M : ℝ≥0∞} (hC : 0 ≤ C) (hM : M ≠ ∞)
    (hdom : ∀ᶠ i in atTop, ∀ x, ‖Q x‖ ≤ C * ‖D i x‖)
    (hfin : ν (Q ⁻¹' closedBall 0 (C*R)) ≠ ∞)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hc : ∀ᵐ x ∂ν, ContinuousAt f (Q x))
    (hb : ∀ x, f x ≤ M) (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun i => ∫⁻ x, f x ∂ν.map (D i)) atTop (𝓝 (∫⁻ x, f x ∂ν.map Q)) := by
  have he (T : E →L[ℝ] E) : ∫⁻ x, f x ∂ν.map T = ∫⁻ x, f (T x) ∂ν :=
    lintegral_map hf T.continuous.measurable
  simp_rw [he]
  let A := Q ⁻¹' closedBall 0 (C*R)
  have ha : MeasurableSet A := Q.continuous.measurable measurableSet_closedBall
  refine tendsto_lintegral_filter_of_dominated_convergence (A.indicator (fun _ => M))
    (Eventually.of_forall fun i => hf.comp (D i).continuous.measurable) ?_ ?_ ?_
  · filter_upwards [hdom] with i hi
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact hb _
    have h : R < ‖D i x‖ := by
      by_contra! hh
      exact hx (mem_closedBall_zero_iff.mpr ((hi x).trans (mul_le_mul_of_nonneg_left hh hC)))
    rw [indicator_of_notMem hx,hs _ h]
  · rw [lintegral_indicator ha,setLIntegral_const]
    exact ENNReal.mul_ne_top hM hfin
  · filter_upwards [hc] with x hx
    exact hx.tendsto.comp (((show Continuous (fun S : E →L[ℝ] E => S x) by fun_prop).tendsto Q).comp hD)
end P21481
