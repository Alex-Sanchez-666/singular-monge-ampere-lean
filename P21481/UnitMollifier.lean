import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def unitMollifier (μ : Measure E) : E → ℝ :=
  (⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (0:E)).normed μ

theorem unitMollifier_spec (μ : Measure E) [μ.IsAddHaarMeasure] :
    ContDiff ℝ 2 (unitMollifier μ) ∧ tsupport (unitMollifier μ) ⊆ closedBall (0:E) 1 ∧
    (∀ x, 0 ≤ unitMollifier μ x) ∧ (∫ x, unitMollifier μ x ∂μ) = 1 := by
  let f : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  exact ⟨f.contDiff_normed (n := 2), (f.tsupport_normed_eq (μ := μ)).subset,
    f.nonneg_normed, f.integral_normed⟩

end P21481
