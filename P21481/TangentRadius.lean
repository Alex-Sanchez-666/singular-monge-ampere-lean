import P21481.SphereCollapse
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

noncomputable def tangentRadius (n z : E) := ‖z‖^2 / (-2*⟪z,n⟫)

theorem tangent_square (hn : ‖n‖ = 1) (z : E) (r : ℝ) :
    dist z (-(r • n))^2 = ‖z‖^2 - r*(-2*⟪z,n⟫) + r^2 := by
  rw [dist_eq_norm,sub_neg_eq_add,norm_add_sq_real,norm_smul,hn,mul_one,
    Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  ring

theorem tangent_radius (hn : ‖n‖ = 1) (hx : x ≠ 0) (hr : 0 < r)
    (hs : x ∈ sphere (-(r • n)) r) :
    0 < -2*⟪x,n⟫ ∧ tangentRadius n x = r := by
  have hh := tangent_square hn x r
  rw [mem_sphere.mp hs] at hh
  have he : ‖x‖^2 = r*(-2*⟪x,n⟫) := by linarith
  have hp : 0 < -2*⟪x,n⟫ :=
    pos_of_mul_pos_right (he ▸ (show 0 < ‖x‖^2 by positivity) : 0 < r*(-2*⟪x,n⟫)) hr.le
  exact ⟨hp,(div_eq_iff hp.ne').mpr he⟩

theorem tangent_closed_iff (hn : ‖n‖ = 1) (hx : x ≠ 0) (hr : 0 < r) :
    x ∈ closedBall (-(r • n)) r ↔ 0 < -2*⟪x,n⟫ ∧ tangentRadius n x ≤ r := by
  have hh := tangent_square hn x r
  rw [mem_closedBall]
  constructor
  · intro h
    have he : ‖x‖^2 ≤ r*(-2*⟪x,n⟫) := by linarith [pow_le_pow_left₀ dist_nonneg h 2]
    have hp := pos_of_mul_pos_right ((show 0 < ‖x‖^2 by positivity).trans_le he) hr.le
    exact ⟨hp,(div_le_iff₀ hp).mpr he⟩
  rintro ⟨hp,he⟩
  exact le_of_sq_le_sq (by linarith [(div_le_iff₀ hp).mp he]) hr.le

theorem tangent_open_iff (hn : ‖n‖ = 1) (x : E) :
    x ∈ ball (-n) 1 ↔ 0 < -2*⟪x,n⟫ ∧ tangentRadius n x < 1 := by
  have hh := tangent_square hn x 1
  rw [one_smul] at hh
  rw [mem_ball]
  constructor
  · intro h
    have he : ‖x‖^2 < 1*(-2*⟪x,n⟫) := by nlinarith [show 0 ≤ dist x (-n) from dist_nonneg]
    have hp : 0 < -2*⟪x,n⟫ := by linarith [sq_nonneg ‖x‖]
    exact ⟨hp,(div_lt_iff₀ hp).mpr he⟩
  rintro ⟨hp,he⟩
  nlinarith [(div_lt_iff₀ hp).mp he]
end P21481
