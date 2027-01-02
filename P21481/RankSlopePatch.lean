import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}


omit [FiniteDimensional ℝ E] in
theorem rank_slope_patch {x p : E} {r d : ℝ} (hx : ‖x‖ ≤ r)
    (hd : 0 < d) (hr : r + 3*d ≤ 1) (hp : p ≠ 0)
    (hs : p ∈ slopes (ball 0 1) u x) :
    ∃ z, ball z d ⊆ ball (0:E) 1 ∧ ∀ y ∈ ball z d, ∀ q ∈ slopes (ball 0 1) u y,
      ‖p‖ ≤ 3 * ‖q‖ := by
  let e := ‖p‖⁻¹ • p
  have he : ‖e‖ = 1 := norm_smul_inv_norm hp
  have hi : ⟪p,e⟫ = ‖p‖ := by
    unfold e
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hp)]
  let z := x + (2*d) • e
  have hdist (y : E) (hy : y ∈ ball z d) : ‖y-x‖ < 3*d := by
    have h : dist z x = 2*d := by
      rw [dist_eq_norm,show z - x = (2*d) • e by unfold z; abel,norm_smul,he,mul_one,
        Real.norm_of_nonneg (by positivity)]
    rw [← dist_eq_norm]
    linarith [dist_triangle y z x,mem_ball.mp hy]
  have hb : ball z d ⊆ ball (0:E) 1 := by
    intro y hy
    apply mem_ball_zero_iff.mpr
    linarith [hdist y hy,norm_le_norm_sub_add y x]
  refine ⟨z,hb,?_⟩
  intro y hy q hq
  have h1 := hs y (hb hy)
  have h2 := hq x (mem_ball_zero_iff.mpr (by linarith))
  rw [← neg_sub y x,inner_neg_right] at h2
  have h3 := (abs_le.mp (abs_real_inner_le_norm p (y-z))).1
  have h4 := mul_le_mul_of_nonneg_left (show ‖y-z‖ ≤ d by
    rw [← dist_eq_norm]; exact (mem_ball.mp hy).le) (norm_nonneg p)
  have h6 : -(‖p‖ * d) ≤ ⟪p,y-z⟫ := (neg_le_neg h4).trans h3
  rw [show y-z = y-x - (2*d) • e by unfold z; abel,inner_sub_right,real_inner_smul_right,hi] at h6
  have h5 := (real_inner_le_norm q (y-x)).trans
    (mul_le_mul_of_nonneg_left (hdist y hy).le (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hd
  linarith
end P21481
