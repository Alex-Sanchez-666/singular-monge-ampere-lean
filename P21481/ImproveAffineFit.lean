import P21481.HessianTangentError
import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem improve_affine_fit {x g : E} {U W V : E → ℝ} {k r q J H : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hJ : 0 ≤ J)
    (h : ∀ y ∈ ball x (q^2*r), |removePlane U g k y - V y| ≤ H ∧
      ContDiffAt ℝ 2 (V-W) y ∧
      |(V-W) y| + r*‖gradient (V-W) y‖ + r^2*‖fderiv ℝ (gradient (V-W)) y‖ ≤ J) :
    ∃ (g' : E) (k' : ℝ), ‖g'‖ ≤ ‖g‖ + J/r ∧
      ∀ y ∈ ball x (q^2*r), |removePlane U g' k' y - W y| ≤ H + J*q^4 := by
  let f := V-W
  have hx : x ∈ ball x (q^2*r) := mem_ball_self (by positivity)
  have hh (y : E) (hy : y ∈ ball x (q^2*r)) : ‖fderiv ℝ (gradient f) y‖ ≤ J/r^2 := by
    rw [le_div_iff₀ (by positivity)]
    unfold f
    linarith [(h y hy).2.2,abs_nonneg ((V-W) y),mul_nonneg hr.le (norm_nonneg (gradient (V-W) y))]
  have hg : ‖gradient f x‖ ≤ J/r := by
    rw [le_div_iff₀ hr]
    have he := (h x hx).2.2
    unfold f
    linarith [abs_nonneg ((V-W) x),mul_nonneg (sq_nonneg r) (norm_nonneg (fderiv ℝ (gradient (V-W)) x))]
  refine ⟨g + gradient f x,k + f x - ⟪gradient f x,x⟫,
    (norm_add_le _ _).trans (add_le_add le_rfl hg),?_⟩
  intro y hy
  have ht := hessian_tangent_error (by positivity : 0 < q^2*r)
    (by positivity : 0 ≤ J/r^2) (f := f) (fun w hw => (h w hw).2.1) hh y hy
  rw [show J/r^2 * (q^2*r)^2 = J*q^4 by field_simp] at ht
  rw [show removePlane U (g + gradient f x) (k + f x - ⟪gradient f x,x⟫) y - W y =
    (removePlane U g k y - V y) + (f y - f x - ⟪gradient f x,y-x⟫) by
      simp only [removePlane,inner_add_left,inner_sub_right,f,Pi.sub_apply]; ring]
  exact (abs_add_le _ _).trans (add_le_add (h y hy).1 ht)

end P21481
