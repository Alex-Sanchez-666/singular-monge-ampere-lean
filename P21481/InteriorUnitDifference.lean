import P21481.ConvexFamilySubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem interior_unit_difference {x : E} {f : E → ℝ} {M : ℝ}
    (hc : ConvexOn ℝ (ball x 3) f) (hn : ∀ w, 0 ≤ f w)
    (hm : 0 < M) (hu : ∀ w ∈ ball x 3, f w ≤ M)
    {y z : E} (hy : dist y x ≤ 1) (hz : dist z x ≤ 1) :
    f y - f z ≤ M * dist z y := by
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc
    (show y ∈ ball x 3 from mem_ball.mpr (by linarith))
  have hs : closedBall y 1 ⊆ ball x 3 := by
    intro w hw
    have hw' := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith [dist_triangle w y x])
  have hnorm : ‖p‖ ≤ M := by
    have hosc (w : E) (hw : w ∈ closedBall y 1) : f w - f y ≤ M :=
      (sub_le_self _ (hn y)).trans (hu w (hs hw))
    simpa using slope_norm_le_osc_div one_pos hm.le hs hosc hp
  have hi := (real_inner_le_norm p (y-z)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  rw [← dist_eq_norm,dist_comm] at hi
  have h := hp z (mem_ball.mpr (by linarith))
  rw [← neg_sub y z,inner_neg_right] at h
  linarith

end P21481
