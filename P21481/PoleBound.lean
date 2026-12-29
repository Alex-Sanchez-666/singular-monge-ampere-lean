import P21481.PrincipalFrame
import P21481.AxisNorm
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem pole_bound {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    {t : ℝ} (ht : 0 < t) (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {x : E} (hx : ‖x‖ ≤ 1)
    (i : Fin d) (hg : p.l i / p.l 0 ≤ a * |⟪p.v i,x⟫|)
    {y : E} (he : y = a • x + (1-a) • (⟪p.v 0,x⟫ • p.v 0)) :
    ‖T y‖ ≤ 2*a*‖T x‖ := by
  have h0 := p.pos 0
  have hi := p.pos i
  have hh := axis_component (A:=T.toLinearMap) (v:=p.v) (w:=p.w)
    (l:=fun j => t / p.l j) (axis_rank p hp) x i
  have h1 : t/p.l i * |⟪p.v i,x⟫| ≤ ‖T x‖ := by
    rw [← abs_of_pos (div_pos ht hi),← abs_mul,← hh]
    exact (abs_real_inner_le_norm _ _).trans (by rw [p.w.norm_eq_one,one_mul]; exact le_rfl)
  have h2 : ‖T (p.v 0)‖ ≤ a * ‖T x‖ := by
    rw [axis_rank p hp,norm_smul,p.w.norm_eq_one,mul_one,Real.norm_of_nonneg (div_pos ht h0).le]
    calc
      _ = t/p.l i * (p.l i / p.l 0) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (div_pos ht hi).le
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : |⟪p.v 0,x⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [p.v.norm_eq_one,one_mul]; exact hx)
  rw [he,map_add,map_smul,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (sub_nonneg.mpr ha'),Real.norm_eq_abs]
  have h4 := mul_le_of_le_one_left (norm_nonneg (T (p.v 0))) h3
  have h5 := mul_le_of_le_one_left (show 0 ≤ |⟪p.v 0,x⟫| * ‖T (p.v 0)‖ by positivity)
    (show 1-a ≤ 1 by linarith)
  linarith
end P21481
