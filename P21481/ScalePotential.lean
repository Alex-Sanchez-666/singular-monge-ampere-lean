import P21481.Normalize

open Set Metric
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank dilation with the compensating potential factor that preserves slopes. -/
noncomputable def rescaled (u : E → ℝ) (R : ℝ) (x : E) : ℝ := u (R • x) / R

theorem smul_closedBall_unit {R : ℝ} (hR : 0 < R) :
    R • closedBall (0:E) 1 = closedBall (0:E) R := by
  simpa [abs_of_pos hR] using smul_closedBall R (0:E) (by norm_num : (0:ℝ) ≤ 1)

theorem rescaled_mem_closedBall {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ closedBall (0:E) 1) : R • x ∈ closedBall (0:E) R := by
  rw [← smul_closedBall_unit hR]
  exact smul_mem_smul_set hx

theorem rescaled_slope_inequality (u : E → ℝ) {R : ℝ} (hR : 0 < R) (x z y : E) :
    (rescaled u R x + ⟪y,z-x⟫ ≤ rescaled u R z) ↔
    (u (R • x) + ⟪y,R • z - R • x⟫ ≤ u (R • z)) := by
  unfold rescaled
  rw [div_add' _ _ _ hR.ne', div_le_div_iff_of_pos_right hR,
    ← smul_sub, real_inner_smul_right]
  rw [mul_comm]

theorem rescaled_slopes (u : E → ℝ) {R : ℝ} (hR : 0 < R) (x : E) :
    slopes (closedBall (0:E) 1) (rescaled u R) x =
      slopes (closedBall (0:E) R) u (R • x) := by
  ext y
  constructor
  · intro hy z hz
    rw [← smul_closedBall_unit hR] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact (rescaled_slope_inequality u hR x w y).mp (hy w hw)
  · intro hy z hz
    exact (rescaled_slope_inequality u hR x z y).mpr
      (hy (R • z) (rescaled_mem_closedBall hR hz))

theorem rescaled_slopeImage (u : E → ℝ) {R : ℝ} (hR : 0 < R) (s : Set E) :
    slopeImage (closedBall (0:E) 1) (rescaled u R) s =
      slopeImage (closedBall (0:E) R) u (R • s) := by
  ext y
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨R • x,smul_mem_smul_set hx,?_⟩
    rwa [rescaled_slopes u hR] at hy
  · rintro ⟨z,⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,hx,?_⟩
    rwa [rescaled_slopes u hR]

theorem rescaled_continuousOn {u : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall (0:E) R)) :
    ContinuousOn (rescaled u R) (closedBall (0:E) 1) :=
  (hu.comp (continuous_const.smul continuous_id).continuousOn
    (fun _ hx => rescaled_mem_closedBall hR hx)).div_const R

theorem rescaled_convexOn {u : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ConvexOn ℝ (closedBall (0:E) R) u) :
    ConvexOn ℝ (closedBall (0:E) 1) (rescaled u R) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro x hx z hz a b ha hb hab
  have h := hu.2 (rescaled_mem_closedBall hR hx) (rescaled_mem_closedBall hR hz) ha hb hab
  have he : R • (a • x + b • z) = a • (R • x) + b • (R • z) := by
    simp only [smul_add, smul_comm R]
  unfold rescaled
  rw [he]
  simp only [smul_eq_mul] at h ⊢
  calc
    _ ≤ (a*u (R • x) + b*u (R • z))/R := div_le_div_of_nonneg_right h hR.le
    _ = _ := by ring

theorem rescaled_nonneg {u : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ∀ x ∈ closedBall (0:E) R, 0 ≤ u x) :
    ∀ x ∈ closedBall (0:E) 1, 0 ≤ rescaled u R x := by
  intro x hx
  exact div_nonneg (hu _ (rescaled_mem_closedBall hR hx)) hR.le

theorem rescaled_zero {u : E → ℝ} (R : ℝ) (hu : u 0 = 0) :
    rescaled u R 0 = 0 := by simp [rescaled,hu]

end P21481
