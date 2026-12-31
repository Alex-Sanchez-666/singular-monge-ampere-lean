import P21481.TangentScale
import P21481.LocalPinchedModel
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem critical_scale {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (y : E) :
    ‖(r^d) • y‖ ^ (1+(d:ℝ)⁻¹) = (r^d*r)*‖y‖^(1+(d:ℝ)⁻¹) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.rpow_add (by positivity : 0 < r^d),Real.rpow_one,
    Real.pow_rpow_inv_natCast hr.le hd.ne']

omit [FiniteDimensional ℝ E] in
theorem tangent_model {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (ω : ℝ) :
    tangentScale d r (modelRadial (E := E) d ω) = modelRadial d ω := by
  funext y
  unfold tangentScale modelRadial
  rw [critical_scale hd hr]
  field_simp

theorem tangent_model_gradient {d : ℕ} (hd : 0 < d) {r ω : ℝ} (hr : 0 < r)
    (hω : 0 < ω) {y : E} (hy : y ≠ 0) :
    gradient (modelRadial d ω) ((r^d) • y) = r • gradient (modelRadial d ω) y := by
  have hc := (model_radial_sections (E := E) hd hω).1
  have hg := gradient_slope isOpen_univ hc (mem_univ y) (model_gradient hd ω hy).differentiableAt
  apply gradient_eq_slope isOpen_univ (mem_univ _)
    (model_gradient hd ω (smul_ne_zero (by positivity) hy)).differentiableAt
  apply (tangent_slope_iff hr).mp
  rw [tangent_model hd hr]
  exact hg

end P21481
