import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem rank_limit_law (μ : Measure E) [μ.IsAddHaarMeasure] (P : Measure E)
    [IsProbabilityMeasure P] {F : ℕ → E → ℝ} {q : ℕ → E → E} {u : E → ℝ}
    (hm : ∀ n, Measurable (q n))
    (he : ∀ n, (rankLaw μ).map (gradient (F n)) = P.map (q n))
    (hq : ∀ y, Tendsto (fun n => q n y) atTop (𝓝 y))
    (hg : ∀ᵐ x ∂rankLaw μ, Tendsto (fun n => gradient (F n) x) atTop (𝓝 (gradient u x))) :
    (rankLaw μ).map (gradient u) = P := by
  have := rankLaw_probability μ
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have ht : Tendsto (fun n => ∫ x, f (gradient (F n) x) ∂rankLaw μ) atTop
      (𝓝 (∫ x, f (gradient u x) ∂rankLaw μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp (gradient_measurable (F n))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _
    exact hg.mono fun x h => (f.continuous.tendsto _).comp h
  have hs : Tendsto (fun n => ∫ y, f (q n y) ∂P) atTop (𝓝 (∫ y, f y ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp (hm n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun y => f.norm_coe_le_norm _
    exact Eventually.of_forall fun y => (f.continuous.tendsto _).comp (hq y)
  rw [integral_map (gradient_measurable _).aemeasurable f.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique (ht.congr' _) hs
  filter_upwards with n
  rw [← integral_map (gradient_measurable _).aemeasurable f.continuous.aestronglyMeasurable,
    he n,integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable]
end P21481
