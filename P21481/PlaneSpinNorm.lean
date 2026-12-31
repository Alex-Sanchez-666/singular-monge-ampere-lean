import P21481.PlaneSpin
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

theorem planeSpin_norm (i j : Fin k) (t : ℝ) (x : E) :
    ‖planeSpin b i j t x‖ = (1+t^2) * ‖x‖ := by
  by_cases hij : i = j
  · subst j
    simp [planeSpin_apply,planeTurn_apply,planePart,norm_smul,Real.norm_of_nonneg
      (show 0 ≤ 1+t^2 by positivity)]
  have h₁ : ⟪x,b i⟫ = ⟪b i,x⟫ := real_inner_comm _ _
  have h₂ : ⟪x,b j⟫ = ⟪b j,x⟫ := real_inner_comm _ _
  have he : ‖planeSpin b i j t x‖ ^ 2 = ((1+t^2) * ‖x‖)^2 := by
    rw [← real_inner_self_eq_norm_sq,planeSpin_apply,planeTurn_apply,planePart_apply b hij]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,h₁,h₂,b.orthonormal.2 hij,
      b.orthonormal.2 (Ne.symm hij)]
    simp only [real_inner_self_eq_norm_sq,b.orthonormal.1]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he

end P21481
