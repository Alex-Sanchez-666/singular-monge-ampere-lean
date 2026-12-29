import Mathlib.Analysis.InnerProductSpace.Basic

open scoped RealInnerProductSpace
namespace P21481

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Slopes over the domain on which the potential is finite. -/
def slopes (D : Set E) (u : E → ℝ) (x : E) : Set E :=
  {y | ∀ z ∈ D, u x + ⟪y, z - x⟫ ≤ u z}

end P21481
