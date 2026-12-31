import P21481.UniformScaledJet
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem SecondExpansion.integral_jet {V : E → ℝ} {x p : E} {C : E →L[ℝ] E}
    (h : SecondExpansion V x p C) (hv : Continuous V) (μ : Measure E)
    (hb : ∀ᵐ u ∂μ, u ∈ closedBall (0:E) 1) {g : E → ℝ} (hg : Integrable g μ)
    (hi : Integrable (fun u => g u * (⟪C u,u⟫ / 2)) μ) :
    Tendsto (fun t => ∫ u, g u * scaledJet V x p t u ∂μ) (𝓝[>] 0)
      (𝓝 (∫ u, g u * (⟪C u,u⟫ / 2) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖g u‖ + ‖g u * (⟪C u,u⟫ / 2)‖) ?_ ?_ (hg.norm.add hi.norm) ?_
  · refine Eventually.of_forall fun t => hg.aestronglyMeasurable.mul ?_
    have hc : Continuous (scaledJet V x p t) := by unfold scaledJet; fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [h.uniform_jet zero_lt_one] with t ht
    filter_upwards [hb] with u hu
    apply le_trans (norm_le_norm_sub_add _ (g u * (⟪C u,u⟫ / 2)))
    refine add_le_add ?_ le_rfl
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (scaledJet _ _ _ _ _ - _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (ht u hu)
  · filter_upwards [hb] with u hu
    apply Tendsto.const_mul
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.uniform_jet (half_pos hε)] with t ht
    rw [Real.dist_eq]
    exact (ht u hu).trans_lt (half_lt_self hε)

end P21481
