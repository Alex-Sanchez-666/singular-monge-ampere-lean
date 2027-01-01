import P21481.MedianZoom
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {u : E → ℝ}

theorem medianZoom_region (d : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hq : ∀ x ∈ ball (0:E) 1, slopes (ball 0 1) u x = {gradient u x}) :
    (fun y => (a^((d:ℝ)⁻¹))⁻¹ • (y-gradient u 0)) ''
      slopeRegion (slopes (ball 0 1) u) a =
    medianZoom d u a '' closedBall (0:E) 1 := by
  ext y
  constructor
  · rintro ⟨z,⟨x,hx,hz⟩,rfl⟩
    rw [hq x (mem_ball_zero_iff.mpr (hx.trans_lt ha')),mem_singleton_iff] at hz
    refine ⟨a⁻¹ • x,?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ ha,mul_one]
      exact hx
    rw [medianZoom,smul_inv_smul₀ ha.ne',hz]
  rintro ⟨x,hx,rfl⟩
  have hn : ‖a • x‖ ≤ a := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le (mem_closedBall_zero_iff.mp hx)
  refine ⟨gradient u (a • x),⟨a • x,hn,?_⟩,rfl⟩
  rw [hq _ (mem_ball_zero_iff.mpr (hn.trans_lt ha'))]
  exact mem_singleton _
end P21481
