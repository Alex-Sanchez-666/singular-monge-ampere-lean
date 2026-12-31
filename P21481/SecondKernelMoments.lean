import P21481.KernelPolynomialDerivative
import P21481.SecondKernelIBP
import P21481.UnitMollifier
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def secondKernel (μ : Measure E) (a b : E) :=
  kernelD a (kernelD b (unitMollifier μ))

theorem secondKernel_continuous (μ : Measure E) [μ.IsAddHaarMeasure] (a b : E) :
    Continuous (secondKernel μ a b) :=
  kernelD_continuous (kernelD_smooth (unitMollifier_spec μ).1 b) a

theorem secondKernel_zero (μ : Measure E) [μ.IsAddHaarMeasure] (a b : E) :
    (∫ u in closedBall (0:E) 1, secondKernel μ a b u ∂μ) = 0 := by
  obtain ⟨hf,hs,_⟩ := unitMollifier_spec μ
  have h := kernel_second_ibp μ hf (contDiff_const (c := (1:ℝ))) hs a b
  have he : kernelD a (fun _ : E => (1:ℝ)) = fun _ => 0 := by funext x; simp [kernelD]
  rw [he] at h
  simpa [secondKernel,kernelD] using h

theorem secondKernel_linear (μ : Measure E) [μ.IsAddHaarMeasure] (a b v : E) :
    (∫ u in closedBall (0:E) 1, secondKernel μ a b u * ⟪v,u⟫ ∂μ) = 0 := by
  obtain ⟨hf,hs,_⟩ := unitMollifier_spec μ
  have hg : ContDiff ℝ 2 (fun u => ⟪v,u⟫) := contDiff_const.inner ℝ contDiff_id
  unfold secondKernel
  rw [kernel_second_ibp μ hf hg hs a b,kernelD_linear]
  simp [kernelD]

theorem secondKernel_quadratic (μ : Measure E) [μ.IsAddHaarMeasure]
    {C : E →L[ℝ] E} (hc : C.toLinearMap.IsSymmetric) (a b : E) :
    (∫ u in closedBall (0:E) 1, secondKernel μ a b u * (⟪C u,u⟫ / 2) ∂μ) = ⟪a,C b⟫ := by
  obtain ⟨hf,hs,_,hi⟩ := unitMollifier_spec μ
  have hg : ContDiff ℝ 2 (fun u => ⟪C u,u⟫ / 2) :=
    (C.contDiff.inner ℝ contDiff_id).div_const _
  unfold secondKernel
  rw [kernel_second_ibp μ hf hg hs a b,kernelD_quadratic a hc,kernelD_linear,
    integral_mul_const,hi,one_mul]
  exact hc a b

end P21481
