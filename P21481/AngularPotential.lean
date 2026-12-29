import P21481.SectionCone
import P21481.RayPotential
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

noncomputable def angularPotential (e : E) (l a : ℕ) (f : V → ℝ) (y : E) :=
  rayMono e l a y * f (sectionAngle V e y)

noncomputable def angularWeight (e : E) (l a : ℕ) (y : E) :=
  rayMono e l a y / ⟪e,y⟫

noncomputable def angularEuler (a : ℕ) (f : V → ℝ) (D : V → V) (w : V) :=
  (a:ℝ)*f w + ⟪D w,w⟫

noncomputable def angularTerm (e : E) (a : ℕ) (f : V → ℝ) (D : V → V) (w : V) :=
  (D w : E) - angularEuler a f D w • e

noncomputable def angularRank (e : E) (l a : ℕ) (f : V → ℝ) (D : V → V) (y : E) : E :=
  let w := sectionAngle V e y
  angularWeight e l a y •
    ((2*(l:ℝ)*f w*⟪e,y⟫/‖y‖^2) • y + angularTerm e a f D w)

omit [FiniteDimensional ℝ E] in
theorem angularWeight_pos (l a : ℕ) (hb : 0 < ⟪e,y⟫) : 0 < angularWeight e l a y :=
  div_pos (rayMono_pos hb l a) hb
end P21481
