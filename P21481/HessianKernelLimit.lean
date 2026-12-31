import P21481.ExpansionKernelLimit
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- The Hessian of a smoothed potential converges on every vector once
the second derivative kernels reproduce quadratic forms and kill affine functions. -/
theorem SecondExpansion.hessian_kernel_limit {V : E → ℝ} {x p : E} {C : E →L[ℝ] E}
    (h : SecondExpansion V x p C) (hv : Continuous V)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (g : E → E → E → ℝ)
    (hg : ∀ a b, Continuous (g a b))
    (h0 : ∀ a b, (∫ u in closedBall (0:E) 1, g a b u ∂μ) = 0)
    (h1 : ∀ a b v, (∫ u in closedBall (0:E) 1, g a b u * ⟪v,u⟫ ∂μ) = 0)
    (h2 : ∀ a b, (∫ u in closedBall (0:E) 1, g a b u * (⟪C u,u⟫ / 2) ∂μ) = ⟪a,C b⟫)
    {D : ℝ → E →ₗ[ℝ] E}
    (hd : ∀ t : ℝ, 0 < t → ∀ a b, ⟪a,D t b⟫ =
      (∫ u in closedBall (0:E) 1, g a b u * V (x + t • u) ∂μ) / t^2)
    (b : E) : Tendsto (fun t => D t b) (𝓝[>] 0) (𝓝 (C b)) := by
  have ha (a : E) : Tendsto (fun t => ⟪a,D t b⟫) (𝓝[>] 0) (𝓝 ⟪a,C b⟫) := by
    rw [← h2 a b]
    apply (h.kernel_limit hv μ (hg a b) (h0 a b) (h1 a b)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hd t ht a b).symm
  let e := stdOrthonormalBasis ℝ E
  have ht := tendsto_finsetSum Finset.univ fun k _ =>
    (ha (e k)).smul (tendsto_const_nhds (x := e k))
  simpa only [e.sum_repr'] using ht

end P21481
