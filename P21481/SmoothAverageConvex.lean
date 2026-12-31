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

theorem unitMollifier_compact : HasCompactSupport (unitMollifier μ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (unitMollifier_spec μ).2.1

theorem average_integrable {V : E → ℝ} (hv : Continuous V) (t : ℝ) (x : E) :
    Integrable (fun u => unitMollifier μ u * V (x + t • u)) μ := by
  have hc : Continuous (fun u => V (x + t • u)) := by fun_prop
  exact ((unitMollifier_spec μ).1.continuous.mul hc).integrable_of_hasCompactSupport
    ((unitMollifier_compact μ).mul_right (f' := fun u => V (x + t • u)))

theorem smoothAverage_convex {V : E → ℝ} (hv : ConvexOn ℝ univ V) (t : ℝ) :
    ConvexOn ℝ univ (smoothAverage μ (unitMollifier μ) V t) := by
  have hc := hv.continuousOn isOpen_univ
  have hi := average_integrable μ (continuousOn_univ.mp hc) t
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  unfold smoothAverage
  rw [smul_eq_mul,smul_eq_mul,← integral_const_mul,← integral_const_mul,← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  apply integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b))
  intro u
  have he : a • x + b • y + t • u = a • (x + t • u) + b • (y + t • u) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
  have hh := mul_le_mul_of_nonneg_left
    (hv.2 (mem_univ (x + t • u)) (mem_univ (y + t • u)) ha hb hab)
    ((unitMollifier_spec μ).2.2.1 u)
  simp only [Pi.add_apply,smul_eq_mul] at hh ⊢
  rw [he]
  linarith only [hh]

end P21481
