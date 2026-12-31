import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import P21481.DistanceExtensionLipschitz
import P21481.DistanceExtensionConvex
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {A D : Set E}

theorem convex_collar (ha : IsCompact A) (hc : Convex ℝ A)
    (ho : IsOpen D) (hs : A ⊆ D) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ A ⊆ interior K ∧ K ⊆ D := by
  obtain ⟨δ,hδ,hd⟩ := ha.exists_cthickening_subset_open ho hs
  refine ⟨cthickening δ A,ha.cthickening,hc.cthickening δ,?_,hd⟩
  intro x hx
  exact thickening_subset_interior_cthickening δ A
    (ball_subset_thickening hx δ (mem_ball_self hδ))

end P21481
