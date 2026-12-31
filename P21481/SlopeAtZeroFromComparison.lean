import P21481.HalfBallSlopeComparison
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
theorem slope_at_zero_from_comparison {F : E → ℝ} (hc : ConvexOn ℝ univ F)
    (h0 : F 0 = 0) (hn : ∀ x, 0 ≤ F x) {e : E} {c : ℝ} (hc' : 0 < c)
    (S : E → E) (M : ℝ)
    (h : ∀ δ > (0:ℝ), ∀ x : E, ‖x‖ < 1 → 0 < ⟪e,x⟫ →
      (1+δ)*F (S x) + c*⟪e,x⟫ - δ*M ≤ F x) :
    c • e ∈ slopes univ F 0 := by
  rw [← slopes_restrict hc (subset_univ (ball (0:E) 1))
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos)]
  intro x hx
  rw [h0,zero_add,sub_zero,real_inner_smul_left]
  rcases le_or_gt ⟪e,x⟫ 0 with ht|ht
  · exact (mul_nonpos_of_nonneg_of_nonpos hc'.le ht).trans (hn x)
  have hl : Tendsto (fun δ : ℝ => (1+δ)*F (S x) + c*⟪e,x⟫ - δ*M)
      (𝓝[>] 0) (𝓝 ((1+0)*F (S x) + c*⟪e,x⟫ - 0*M)) := by
    apply Continuous.continuousWithinAt
    fun_prop
  have hu := le_of_tendsto hl (eventually_mem_nhdsWithin.mono
    (fun δ hδ => h δ hδ x (mem_ball_zero_iff.mp hx) ht))
  linarith [hn (S x)]

end P21481
