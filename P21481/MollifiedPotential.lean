import P21481.ConvexHessianNonneg
import P21481.SmoothAverageDistance
import P21481.MollifiedHessian
import P21481.SmoothAverage
import P21481.UnitMollifier
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem mollified_lipschitz {V : E → ℝ} {K : NNReal} (hv : LipschitzWith K V) (t : ℝ) :
    LipschitzWith K (smoothAverage μ (unitMollifier μ) V t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using smoothAverage_dist μ hv t t x y

theorem mollified_error {V : E → ℝ} {K : NNReal} (hv : LipschitzWith K V) (t : ℝ) (x : E) :
    dist (smoothAverage μ (unitMollifier μ) V t x) (V x) ≤ (K:ℝ) * |t| := by
  simpa only [smoothAverage_zero,dist_self,zero_add,Real.dist_eq,sub_zero] using
    smoothAverage_dist μ hv t 0 x x

theorem mollified_value_limit {V : E → ℝ} {K : NNReal} (hv : LipschitzWith K V) (x : E) :
    Tendsto (fun t => smoothAverage μ (unitMollifier μ) V t x) (𝓝 0) (𝓝 (V x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => (K:ℝ) * |t|) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => (K:ℝ) * |t|) by fun_prop).tendsto 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun t => mollified_error μ hv t x)

theorem mollified_hessian_nonneg {V : E → ℝ} (hv : ConvexOn ℝ univ V) {t : ℝ}
    (ht : t ≠ 0) (x v : E) :
    0 ≤ ⟪fderiv ℝ (gradient (smoothAverage μ (unitMollifier μ) V t)) x v,v⟫ :=
  convex_hessian_nonneg (smoothAverage_convex μ hv t)
    (smoothAverage_smooth μ (n := 2) (unitMollifier_compact μ) (unitMollifier_spec μ).1
      (continuousOn_univ.mp (hv.continuousOn isOpen_univ)) ht) x v

end P21481
