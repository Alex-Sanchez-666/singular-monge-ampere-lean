import P21481.HessianTangentError
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

theorem schauder_gradient_bound {M J : ℝ} (hm : 0 ≤ M) (hj : 0 ≤ J)
    (hd : ∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y ∧ |u y| ≤ J)
    (hh : ∀ y ∈ closedBall (0:E) (3/4), ‖fderiv ℝ (gradient u) y‖ ≤ M)
    (hx : x ∈ ball (0:E) (1/2)) :
    ‖gradient u x‖ ≤ 16*J + M := by
  by_cases hz : gradient u x = 0
  · rw [hz,norm_zero]
    positivity
  let e := ‖gradient u x‖⁻¹ • gradient u x
  have hn : ‖e‖ = 1 := norm_smul_inv_norm hz
  let y := x + (1/8:ℝ) • e
  have hy : y ∈ ball x (1/4) := by
    rw [mem_ball,dist_eq_norm]
    unfold y
    rw [add_sub_cancel_left,norm_smul,hn]
    norm_num
  have hs : ball x (1/4) ⊆ closedBall (0:E) (3/4) := by
    intro z hz'
    rw [mem_closedBall]
    linarith [dist_triangle z x 0,mem_ball.mp hx,mem_ball.mp hz']
  have hs' : ball x (1/4) ⊆ ball (0:E) 1 :=
    hs.trans (closedBall_subset_ball (by norm_num))
  have ht := hessian_tangent_error (x:=x) (r:=1/4) (by norm_num) hm
    (fun z h => (hd z (hs' h)).1) (fun z h => hh z (hs h)) y hy
  have he : ⟪gradient u x,y-x⟫ = (1/8:ℝ) * ‖gradient u x‖ := by
    unfold y e
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,pow_two,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  rw [he] at ht
  linarith [(abs_le.mp ht).1,(abs_le.mp (hd y (hs' hy)).2).2,
    (abs_le.mp (hd x (hs' (mem_ball_self (by norm_num)))).2).1]
end P21481
