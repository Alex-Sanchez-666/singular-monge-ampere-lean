import P21481.Inward
import Mathlib.Analysis.InnerProductSpace.Convex
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}


theorem interior_normal_zero (ho : IsOpen X) {y : E} (hy : y ∈ X) :
    outerNormals X y = {0} := by
  ext z
  constructor
  · intro hz
    by_contra hn
    have := strict_inward ho hy hz hn
    simp at this
  rintro rfl
  intro x _
  simp

theorem ball_closure_strict : StrictConvex ℝ (closure (ball (0:E) 1)) := by
  rw [closure_ball _ one_ne_zero]
  exact strictConvex_closedBall ℝ _ _
end P21481
