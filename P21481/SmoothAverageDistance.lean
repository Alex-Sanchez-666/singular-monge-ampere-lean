import P21481.SmoothAverageConvex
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

theorem smoothAverage_dist {V : E → ℝ} {K : NNReal} (hv : LipschitzWith K V)
    (s t : ℝ) (x y : E) :
    dist (smoothAverage μ (unitMollifier μ) V s x) (smoothAverage μ (unitMollifier μ) V t y) ≤
      (K:ℝ) * (dist x y + dist s t) := by
  obtain ⟨hf,hs,hp,hi⟩ := unitMollifier_spec μ
  have hk := hf.continuous.integrable_of_hasCompactSupport (μ := μ) (unitMollifier_compact μ)
  let M := (K:ℝ) * (dist x y + dist s t)
  rw [dist_eq_norm]
  unfold smoothAverage
  rw [← integral_sub (average_integrable μ hv.continuous s x)
    (average_integrable μ hv.continuous t y)]
  have hm : (∫ u, unitMollifier μ u * M ∂μ) = M := by rw [integral_mul_const,hi,one_mul]
  refine le_trans (norm_integral_le_of_norm_le (hk.mul_const M) ?_) hm.le
  refine Eventually.of_forall fun u => ?_
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (hp u)]
  by_cases hu : u ∈ closedBall (0:E) 1
  · apply mul_le_mul_of_nonneg_left _ (hp u)
    rw [← dist_eq_norm]
    refine (hv.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [mem_closedBall,dist_zero_right] at hu
    rw [dist_eq_norm,add_sub_add_comm,← sub_smul,dist_eq_norm,dist_eq_norm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  · have hz : unitMollifier μ u = 0 := by
      by_contra hh
      exact hu (hs (subset_closure (show u ∈ Function.support (unitMollifier μ) from hh)))
    simp [hz]

theorem smoothAverage_zero (V : E → ℝ) (x : E) :
    smoothAverage μ (unitMollifier μ) V 0 x = V x := by
  simp only [smoothAverage,zero_smul,add_zero,integral_mul_const,(unitMollifier_spec μ).2.2.2,one_mul]

end P21481
