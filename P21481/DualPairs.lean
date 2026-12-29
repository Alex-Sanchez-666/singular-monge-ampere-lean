import P21481.Conjugate
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}

theorem dual_convex (hc : ConvexOn ℝ (ball (0:E) 1) u) :
    ConvexOn ℝ univ (dualBall u) := by
  let : Nonempty (ball (0:E) 1) := ⟨⟨0,by simp⟩⟩
  refine ⟨convex_univ,?_⟩
  intro y _ z _ a b ha hb hab
  apply ciSup_le
  intro x
  have hy : ⟪y,(x:E)⟫ - u x ≤ dualBall u y := le_ciSup (dualBall_bddAbove hc y) x
  have hz : ⟪z,(x:E)⟫ - u x ≤ dualBall u z := le_ciSup (dualBall_bddAbove hc z) x
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hz hb,
    congrArg (fun c : ℝ => c*u x) hab]

theorem dual_rank_norm (hc : ConvexOn ℝ (ball (0:E) 1) u) {x y : E}
    (hx : x ∈ slopes univ (dualBall u) y) : ‖x‖ ≤ 1 := by
  have h := hx (y+x) (mem_univ _)
  rw [add_sub_cancel_left,real_inner_self_eq_norm_sq] at h
  have ht := (dualBall_lipschitz hc).dist_le_mul (y+x) y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,add_sub_cancel_left] at ht
  nlinarith [(abs_le.mp ht).2]

theorem dual_pair_iff (hc : ConvexOn ℝ (ball (0:E) 1) u) {x y : E}
    (hx : x ∈ ball (0:E) 1) :
    x ∈ slopes univ (dualBall u) y ↔ y ∈ slopes (ball 0 1) u x := by
  refine ⟨?_,dualBall_slope hc hx⟩
  intro h z hz
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc hx
  have ht := h p (mem_univ _)
  rw [dualBall_eq_of_slope hc hx hp,real_inner_comm (p-y) x,inner_sub_left] at ht
  have hs : ⟪y,z⟫ - u z ≤ dualBall u y := le_ciSup (dualBall_bddAbove hc y) ⟨z,hz⟩
  rw [inner_sub_right]
  linarith

theorem dual_rank_compact (hc : ConvexOn ℝ (ball (0:E) 1) u) (y : E) :
    IsCompact (slopes univ (dualBall u) y) := by
  have hs : slopes univ (dualBall u) y =
      ⋂ z : E, {x : E | dualBall u y + ⟪x,z-y⟫ ≤ dualBall u z} := by
    ext
    simp [slopes]
  have hcl : IsClosed (slopes univ (dualBall u) y) := by
    rw [hs]
    exact isClosed_iInter fun _ =>
      isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const
  exact (isCompact_closedBall (0:E) 1).of_isClosed_subset hcl fun x hx => by
    rw [mem_closedBall,dist_zero_right]
    exact dual_rank_norm hc hx
end P21481
