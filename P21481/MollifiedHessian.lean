import P21481.HessianKernelDerivative
import P21481.SecondKernelMoments
import P21481.SmoothAverageTwice
import P21481.SmoothAverageSmooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At each point of second-order expansion the classical Hessians of
the mollifications converge on every vector to the expansion operator. -/
theorem SecondExpansion.mollified_hessian {V : E → ℝ} {x p : E} {C : E →L[ℝ] E}
    (h : SecondExpansion V x p C) (hv : Continuous V)
    (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) :
    Tendsto (fun t : ℝ => fderiv ℝ (gradient (smoothAverage μ (unitMollifier μ) V t)) x v)
      (𝓝[>] 0) (𝓝 (C v)) := by
  obtain ⟨hf,hs,_⟩ := unitMollifier_spec μ
  have hk : HasCompactSupport (unitMollifier μ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  refine h.hessian_kernel_limit hv μ (fun a b => secondKernel μ b a)
    (fun a b => secondKernel_continuous μ b a)
    (fun a b => secondKernel_zero μ b a)
    (fun a b => secondKernel_linear μ b a) ?_
    (D := fun t => (fderiv ℝ (gradient (smoothAverage μ (unitMollifier μ) V t)) x).toLinearMap)
    ?_ v
  · intro a b
    rw [secondKernel_quadratic μ h.1 b a,real_inner_comm (C a) b]
    exact h.1 a b
  intro t ht a b
  have hg : ContDiff ℝ 2 (smoothAverage μ (unitMollifier μ) V t) :=
    smoothAverage_smooth μ (n := 2) hk hf hv ht.ne'
  change ⟪a,fderiv ℝ (gradient (smoothAverage μ (unitMollifier μ) V t)) x b⟫ = _
  rw [hessian_kernelD hg,smoothAverage_twice μ hk hf hv ht.ne']
  unfold smoothAverage secondKernel
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y ∉ tsupport (kernelD a (unitMollifier μ)) :=
    fun h' => hy (hs (kernelD_support a _ h'))
  rw [show kernelD b (kernelD a (unitMollifier μ)) y = 0 by
    unfold kernelD at *
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl,zero_mul]

end P21481
