import P21481.KernelDirectionalDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem kernel_second_ibp (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hs : tsupport f ⊆ closedBall (0:E) 1)
    (a b : E) :
    (∫ x in closedBall (0:E) 1, kernelD a (kernelD b f) x * g x ∂μ) =
      ∫ x, f x * kernelD b (kernelD a g) x ∂μ := by
  have hk : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport f) hs
  have hkb : HasCompactSupport (kernelD b f) := hk.fderiv_apply ℝ b
  have hz : ∀ x ∉ closedBall (0:E) 1, kernelD a (kernelD b f) x * g x = 0 := by
    intro x hx
    have hn : x ∉ tsupport (kernelD b f) := fun h => hx (hs (kernelD_support b f h))
    unfold kernelD at *
    rw [fderiv_of_notMem_tsupport ℝ hn]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    kernel_ibp μ (kernelD_smooth hf b) (hg.of_le (by norm_num)) hkb a,
    kernel_ibp μ (hf.of_le (by norm_num)) (kernelD_smooth hg a) hk b,neg_neg]

end P21481
