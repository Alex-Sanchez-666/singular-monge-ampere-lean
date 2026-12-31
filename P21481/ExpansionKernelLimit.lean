import P21481.IntegralScaledJet
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- Test the rescaled potential against a signed kernel annihilating
affine functions. For a second derivative of a mollifier these are the
zeroth and first moment cancellations. -/
theorem SecondExpansion.kernel_limit {V : E → ℝ} {x p : E} {C : E →L[ℝ] E}
    (h : SecondExpansion V x p C) (hv : Continuous V)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] {g : E → ℝ} (hg : Continuous g)
    (h0 : (∫ u in closedBall (0:E) 1, g u ∂μ) = 0)
    (h1 : ∀ v, (∫ u in closedBall (0:E) 1, g u * ⟪v,u⟫ ∂μ) = 0) :
    Tendsto (fun t : ℝ => (∫ u in closedBall (0:E) 1, g u * V (x + t • u) ∂μ) / t^2)
      (𝓝[>] 0) (𝓝 (∫ u in closedBall (0:E) 1, g u * (⟪C u,u⟫ / 2) ∂μ)) := by
  let B := closedBall (0:E) 1
  have hk : IsCompact B := isCompact_closedBall _ _
  have hi (f : E → ℝ) (hf : Continuous f) : Integrable f (μ.restrict B) :=
    hf.continuousOn.integrableOn_compact hk
  have ht := h.integral_jet hv (μ.restrict B) (ae_restrict_mem measurableSet_closedBall)
    (hi g hg) (hi _ (by fun_prop))
  apply ht.congr
  intro t
  have ha (u : E) : g u * scaledJet V x p t u =
      (g u * V (x + t • u) - g u * V x - (g u * ⟪p,u⟫) * t) / t^2 := by
    unfold scaledJet
    rw [real_inner_smul_right]
    ring
  simp only [ha]
  rw [integral_div,integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_mul_const (V x),integral_mul_const t]
  unfold B
  rw [h0,h1,zero_mul,zero_mul,sub_zero,sub_zero]

end P21481
