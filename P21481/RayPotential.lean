import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

noncomputable def rayMono (e : E) (m n : ℕ) (y : E) : ℝ :=
  (‖y‖^2)^m * (⟪e,y⟫⁻¹)^n

noncomputable def rayH (e : E) (a : ℕ) := rayMono e (a+2) a

noncomputable def rayC (e : E) (a : ℕ) (y : E) :=
  (2*((a:ℝ)+2)) * rayMono e (a+1) a y

noncomputable def rayD (e : E) (a : ℕ) (y : E) :=
  -(a:ℝ) * rayMono e (a+2) (a+1) y

noncomputable def rayF (e : E) (a : ℕ) (y : E) : E :=
  rayC e a y • y + rayD e a y • e

noncomputable def rayLog (e : E) (m n : ℕ) (y : E) : E →L[ℝ] ℝ :=
  (2*(m:ℝ)/‖y‖^2) • innerSL ℝ y - ((n:ℝ)/⟪e,y⟫) • innerSL ℝ e

theorem ray_ne_zero (hb : 0 < ⟪e,y⟫) : y ≠ 0 := by
  rintro rfl
  simp at hb

theorem rayMono_pos (hb : 0 < ⟪e,y⟫) (m n : ℕ) : 0 < rayMono e m n y := by
  have hy := ray_ne_zero hb
  unfold rayMono
  positivity
end P21481
