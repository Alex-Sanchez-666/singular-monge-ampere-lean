import P21481.AlexandrovInteriorHalf
import P21481.StrictInteriorTwo
import P21481.Support
import P21481.TiltSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem sectionTilt_radius (hz : z ∈ ball x r) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/2 ∧ closedBall z R ⊆ ball x r := by
  obtain ⟨s,hs,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
  exact ⟨min s (1/2),lt_min hs (by norm_num),min_le_right _ _,
    (closedBall_subset_closedBall (min_le_left _ _)).trans ht⟩

theorem sectionTilt_holder (hR : R ≤ 1/2)
    (hc : ∀ w ∈ closedBall z R, ContDiffAt ℝ 2 ρ w) :
    ∃ H > (0:ℝ), ∀ y ∈ closedBall z R, ∀ w ∈ closedBall z R,
      |ρ y - ρ w| ≤ H * Real.sqrt ‖y-w‖ := by
  have hd : ContDiffOn ℝ 2 ρ (closedBall z R) := fun w hw => (hc w hw).contDiffWithinAt
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall z R) (isCompact_closedBall z R)
  refine ⟨(L:ℝ)+1,by positivity,?_⟩
  intro y hy w hw
  have h := hL.dist_le_mul y hy w hw
  rw [Real.dist_eq,dist_eq_norm] at h
  have ht : ‖y-w‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [mem_closedBall.mp hy,mem_closedBall.mp hw,dist_triangle_right y w z]
  have hs : ‖y-w‖ ≤ Real.sqrt ‖y-w‖ := by
    nlinarith [Real.sq_sqrt (norm_nonneg (y-w)),Real.sqrt_nonneg ‖y-w‖,norm_nonneg (y-w)]
  exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hs (norm_nonneg _)
    (by positivity))

end P21481
