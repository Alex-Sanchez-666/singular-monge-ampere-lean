import P21481.Support

open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex conjugate restricted to the open unit rank ball. -/
noncomputable def dualBall (u : E → ℝ) (y : E) : ℝ :=
  ⨆ x : ball (0:E) 1, ⟪y,(x:E)⟫ - u x

variable [FiniteDimensional ℝ E]

theorem dualBall_bddAbove {u : E → ℝ} (hc : ConvexOn ℝ (ball (0:E) 1) u) (y : E) :
    BddAbove (range (fun x : ball (0:E) 1 => ⟪y,(x:E)⟫ - u x)) := by
  obtain ⟨p,hp⟩ := slopes_nonempty isOpen_ball hc (by simp : (0:E) ∈ ball (0:E) 1)
  refine ⟨‖y-p‖ - u 0, ?_⟩
  rintro _ ⟨x,rfl⟩
  have hs := hp x x.property
  rw [sub_zero] at hs
  have hi := real_inner_le_norm (y-p) (x:E)
  rw [inner_sub_left] at hi
  have hx : ‖(x:E)‖ ≤ 1 := by
    exact (by simpa only [mem_ball, dist_zero_right] using x.property : ‖(x:E)‖ < 1).le
  have hh := mul_le_mul_of_nonneg_left hx (norm_nonneg (y-p))
  nlinarith

theorem dualBall_lipschitz {u : E → ℝ} (hc : ConvexOn ℝ (ball (0:E) 1) u) :
    LipschitzWith 1 (dualBall u) := by
  let : Nonempty (ball (0:E) 1) := ⟨⟨0,by simp⟩⟩
  have hle (y z : E) : dualBall u y ≤ dualBall u z + ‖y-z‖ := by
    apply ciSup_le
    intro x
    have hz : ⟪z,(x:E)⟫ - u x ≤ dualBall u z :=
      le_ciSup (dualBall_bddAbove hc z) x
    have hi := real_inner_le_norm (y-z) (x:E)
    rw [inner_sub_left] at hi
    have hx : ‖(x:E)‖ ≤ 1 := by
      exact (by simpa only [mem_ball, dist_zero_right] using x.property : ‖(x:E)‖ < 1).le
    nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (y-z))]
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [hle y z]
  · have hh := hle z y
    rw [norm_sub_rev] at hh
    linarith

theorem dualBall_eq_of_slope {u : E → ℝ} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {x y : E} (hx : x ∈ ball (0:E) 1) (hy : y ∈ slopes (ball (0:E) 1) u x) :
    dualBall u y = ⟪y,x⟫ - u x := by
  let : Nonempty (ball (0:E) 1) := ⟨⟨x,hx⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro z
    have h := hy z z.property
    rw [inner_sub_right] at h
    linarith
  · exact le_ciSup (dualBall_bddAbove hc y) ⟨x,hx⟩

/-- A primal supporting slope yields the inverse supporting slope of the conjugate. -/
theorem dualBall_slope {u : E → ℝ} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {x y : E} (hx : x ∈ ball (0:E) 1) (hy : y ∈ slopes (ball (0:E) 1) u x) :
    x ∈ slopes univ (dualBall u) y := by
  intro z _
  rw [dualBall_eq_of_slope hc hx hy, real_inner_comm (z-y) x, inner_sub_left]
  have hz : ⟪z,x⟫ - u x ≤ dualBall u z :=
    le_ciSup (dualBall_bddAbove hc z) ⟨x,hx⟩
  linarith
end P21481
