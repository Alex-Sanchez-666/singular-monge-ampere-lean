import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem sphere_annular_ball {x : E} (hx : ‖x‖ = 1) (y : E) (hy : y ∈ ball x (1/4)) :
    ‖y‖ ∈ Ioo (1/2:ℝ) 2 := by
  have hh := abs_norm_sub_norm_le y x
  rw [mem_ball,dist_eq_norm] at hy
  rw [hx,abs_le] at hh
  constructor <;> linarith

theorem affine_slope_test {x p g : E} {U W : E → ℝ} {k r η B : ℝ} (hr : 0 < r)
    (hp : p ∈ slopes univ U x) (m : E)
    (hf : ∀ y ∈ ball x r, |removePlane U g k y - W y| ≤ η)
    (hw : ∀ y ∈ ball x r, |W y - W x - ⟪m,y-x⟫| ≤ B*r^2) :
    ‖p-m‖ ≤ ‖g‖ + (4*η/r + 2*B*r) := by
  let v := p-m-g
  have hh (y : E) (hy : y ∈ ball x r) : ⟪v,y-x⟫ ≤ 2*η + B*r^2 := by
    have h1 := (abs_le.mp (hf y hy)).2
    have h2 := (abs_le.mp (hf x (mem_ball_self hr))).1
    have h3 := (abs_le.mp (hw y hy)).2
    have h4 := hp y (mem_univ _)
    simp only [v,inner_sub_left,inner_sub_right,removePlane] at *
    linarith
  have hn : ‖v‖ * (r/2) ≤ 2*η+B*r^2 := by
    by_cases hv : v = 0
    · simpa [hv] using hh x (mem_ball_self hr)
    let a := r/2/‖v‖
    have ha : 0 < a := by unfold a; positivity
    have he : a*‖v‖ = r/2 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
    have hy : x + a • v ∈ ball x r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,he]
      linarith
    have ht := hh _ hy
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,he] at ht
    rwa [mul_comm ‖v‖]
  have hv : ‖v‖ ≤ 4*η/r + 2*B*r := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hr]
    linarith
  rw [show p-m = g+v by unfold v; abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hv)

end P21481
