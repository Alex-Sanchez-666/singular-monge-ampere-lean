import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}


theorem rank_local_lipschitz (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {r L : ℝ} (hr : r < 1)
    (hb : ∀ x, ‖x‖ ≤ r → ∀ p ∈ slopes (ball 0 1) u x, ‖p‖ ≤ L)
    {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist (u x) (u y) ≤ L * dist x y := by
  have H (a b : E) (ha : ‖a‖ ≤ r) (hb' : ‖b‖ ≤ r) :
      u a - u b ≤ L * dist a b := by
    obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc (mem_ball_zero_iff.mpr (ha.trans_lt hr))
    have hs := hp b (mem_ball_zero_iff.mpr (hb'.trans_lt hr))
    rw [← neg_sub a b,inner_neg_right] at hs
    have hi := (real_inner_le_norm p (a-b)).trans
      (mul_le_mul_of_nonneg_right (hb a ha p hp) (norm_nonneg _))
    rw [dist_eq_norm]
    linarith
  rw [Real.dist_eq,abs_le]
  have h := H y x hy hx
  rw [dist_comm] at h
  exact ⟨by linarith,H x y hx hy⟩

omit [FiniteDimensional ℝ E] in
theorem rank_limit_convex {F : ℕ → E → ℝ}
    (hc : ∀ n, ConvexOn ℝ (ball (0:E) 1) (F n))
    (ht : ∀ x ∈ ball (0:E) 1, Tendsto (fun n => F n x) atTop (𝓝 (u x))) :
    ConvexOn ℝ (ball (0:E) 1) u := by
  refine ⟨convex_ball _ _,?_⟩
  intro x hx y hy a b ha hb hab
  apply le_of_tendsto_of_tendsto (ht _ (convex_ball _ _ hx hy ha hb hab))
    (((ht x hx).const_smul a).add ((ht y hy).const_smul b))
  exact Eventually.of_forall fun n => (hc n).2 hx hy ha hb hab
end P21481
