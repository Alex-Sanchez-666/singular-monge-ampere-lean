import P21481.SingularPolar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem projected_integral_limit (ν : Measure E) (D : ℕ → E →L[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto D atTop (𝓝 Q)) {C R M : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ᶠ i in atTop, ∀ x, ‖Q x‖ ≤ C * ‖D i x‖)
    (hfin : ν (Q ⁻¹' closedBall 0 (C*R)) ≠ ∞)
    {f : E → ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hs : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun i => ∫ x, f x ∂ν.map (D i)) atTop (𝓝 (∫ x, f x ∂ν.map Q)) := by
  have he (T : E →L[ℝ] E) : ∫ x, f x ∂ν.map T = ∫ x, f (T x) ∂ν :=
    integral_map T.continuous.measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [he]
  let A := Q ⁻¹' closedBall 0 (C*R)
  have ha : MeasurableSet A := Q.continuous.measurable measurableSet_closedBall
  refine tendsto_integral_filter_of_dominated_convergence (A.indicator (fun _ => M))
    (Eventually.of_forall fun i => (hf.comp (D i).continuous).aestronglyMeasurable) ?_
    ((integrableOn_const hfin).integrable_indicator ha) ?_
  · filter_upwards [hdom] with i hi
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact hb _
    have h : R < ‖D i x‖ := by
      by_contra! hh
      exact hx (mem_closedBall_zero_iff.mpr ((hi x).trans (mul_le_mul_of_nonneg_left hh hC)))
    rw [indicator_of_notMem hx,hs _ h,norm_zero]
  · exact Eventually.of_forall fun x =>
      (hf.tendsto (Q x)).comp (((show Continuous (fun S : E →L[ℝ] E => S x) by fun_prop).tendsto Q).comp hD)
end P21481
