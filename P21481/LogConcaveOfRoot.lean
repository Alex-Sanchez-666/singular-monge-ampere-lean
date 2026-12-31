import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Pointwise

theorem log_concave_of_root {D : Set E} {w : E → ℝ≥0∞} {n : ℕ}
    (hn : 0 < n) (hw : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hr : ConcaveOn ℝ D (fun x => (w x).toReal ^ (n:ℝ)⁻¹)) :
    ConcaveOn ℝ D (fun x => Real.log (w x).toReal) := by
  have hp (x : E) (hx : x ∈ D) := ENNReal.toReal_pos (hw x hx).1.ne' (hw x hx).2
  have hs (x : E) (hx : x ∈ D) : 0 < (w x).toReal ^ (n:ℝ)⁻¹ := Real.rpow_pos_of_pos (hp x hx) _
  refine ⟨hr.1,?_⟩
  intro x hx y hy a b ha hb hab
  have he := hr.2 hx hy ha hb hab
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr (hs x hx)) (mem_Ioi.mpr (hs y hy)) ha hb hab
  have ht : 0 < a • (w x).toReal ^ (n:ℝ)⁻¹ + b • (w y).toReal ^ (n:ℝ)⁻¹ :=
    mem_Ioi.mp (strictConcaveOn_log_Ioi.concaveOn.1 (mem_Ioi.mpr (hs x hx)) (mem_Ioi.mpr (hs y hy)) ha hb hab)
  have hu := hl.trans (Real.log_le_log ht he)
  simp only [smul_eq_mul,Real.log_rpow (hp x hx),Real.log_rpow (hp y hy),
    Real.log_rpow (hp _ (hr.1 hx hy ha hb hab))] at hu
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)⁻¹ by positivity)
  simp only [smul_eq_mul]
  linarith only [hu]

end P21481
