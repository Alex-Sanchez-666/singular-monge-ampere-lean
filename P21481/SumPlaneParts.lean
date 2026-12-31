import P21481.PlaneSpin
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

theorem sum_planeTurn (x : E) : ∑ i, ∑ j, planeTurn b i j x = 0 := by
  simp_rw [planeTurn_apply,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => ⟪b i,x⟫ • b j),sub_self]

theorem sum_planePart (x : E) :
    ∑ i, ∑ j, planePart b i j x = (2*((k:ℝ)-1)) • x := by
  let f := fun i => ⟪b i,x⟫ • b i
  have hf : ∑ i, f i = x := by simpa only [f,OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  have he (i j : Fin k) : planePart b i j x =
      f i + f j - (if i = j then f i + f i else 0) := by
    by_cases hij : i = j
    · subst j; simp [planePart]
    · simp [planePart_apply b hij,hij,f]
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [hf,Finset.sum_add_distrib,← Finset.smul_sum]
  module

end P21481
