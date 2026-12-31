import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

noncomputable def planeTurn (i j : Fin k) : E →ₗ[ℝ] E :=
  (innerSL ℝ (b i)).toLinearMap.smulRight (b j) -
  (innerSL ℝ (b j)).toLinearMap.smulRight (b i)

theorem planeTurn_apply (i j : Fin k) (x : E) :
    planeTurn b i j x = ⟪b i,x⟫ • b j - ⟪b j,x⟫ • b i := rfl

noncomputable def planePart (i j : Fin k) : E →ₗ[ℝ] E :=
  if i = j then 0 else (innerSL ℝ (b i)).toLinearMap.smulRight (b i) +
    (innerSL ℝ (b j)).toLinearMap.smulRight (b j)

theorem planePart_apply {i j : Fin k} (h : i ≠ j) (x : E) :
    planePart b i j x = ⟪b i,x⟫ • b i + ⟪b j,x⟫ • b j := by
  simp [planePart,h]

noncomputable def planeSpin (i j : Fin k) (t : ℝ) : E →ₗ[ℝ] E :=
  (1+t^2) • LinearMap.id + (2*t) • planeTurn b i j - (2*t^2) • planePart b i j

theorem planeSpin_apply (i j : Fin k) (t : ℝ) (x : E) :
    planeSpin b i j t x =
      (1+t^2) • x + (2*t) • planeTurn b i j x - (2*t^2) • planePart b i j x := rfl

end P21481
