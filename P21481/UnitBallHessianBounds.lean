import P21481.UnitBallHessian
import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem unit_ball_hessian_bounds {V : E → ℝ} {x : E} {c r m B M : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ ball x (c*r), ContDiffAt ℝ 2 V y ∧
      (∀ v, m*‖v‖^2 ≤ ⟪fderiv ℝ (gradient V) y v,v⟫ ∧ ⟪fderiv ℝ (gradient V) y v,v⟫ ≤ B*‖v‖^2) ∧
      ∀ z ∈ ball x (c*r), ‖fderiv ℝ (gradient V) y - fderiv ℝ (gradient V) z‖ ≤
        M*Real.sqrt (‖y-z‖/r)) :
    let H := fderiv ℝ (gradient (fun w => V (x + r • w) / r^2))
    ∀ y ∈ ball (0:E) c, (∀ v, m*‖v‖^2 ≤ ⟪H y v,v⟫ ∧ ⟪H y v,v⟫ ≤ B*‖v‖^2) ∧
      ∀ z ∈ ball (0:E) c, ‖H y - H z‖ ≤ M*Real.sqrt ‖y-z‖ := by
  intro H
  have hi (y : E) (hy : y ∈ ball (0:E) c) : x + r • y ∈ ball x (c*r) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hy) hr
  have he (y : E) (hy : y ∈ ball (0:E) c) : H y = fderiv ℝ (gradient V) (x + r • y) :=
    unit_ball_hessian V x y hr (h _ (hi y hy)).1
  intro y hy
  rw [he y hy]
  refine ⟨(h _ (hi y hy)).2.1,?_⟩
  intro z hz
  rw [he z hz]
  have hh := (h _ (hi y hy)).2.2 _ (hi z hz)
  rwa [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ hr.ne'] at hh

end P21481
