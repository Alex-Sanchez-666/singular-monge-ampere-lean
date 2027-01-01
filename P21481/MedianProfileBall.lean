import P21481.MedianZoom
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem medianProfile_ray {d : ℕ} (hd : 0 < d) {R : ℝ} {x : E} (hx : ‖x‖ = 1)
    {s : ℝ} (hs : 0 ≤ s) : medianProfile d R ((s^d) • x) = (R*s) • x := by
  rcases hs.eq_or_lt with rfl|hp
  · simp [medianProfile,hd.ne']
  rw [medianProfile,norm_smul,Real.norm_of_nonneg (by positivity),hx,mul_one,
    smul_smul,mul_assoc,Real.rpow_sub (by positivity : 0 < s^d),Real.rpow_one,
    div_mul_cancel₀ _ (by positivity),Real.pow_rpow_inv_natCast hp.le hd.ne']

theorem medianProfile_ball {d : ℕ} (hd : 0 < d) {R : ℝ} (hr : 0 < R) :
    medianProfile d R '' closedBall (0:E) 1 = closedBall (0:E) R := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff,medianProfile_norm hd hr]
    exact mul_le_of_le_one_right hr.le
      (Real.rpow_le_one (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) (by positivity))
  intro hy
  by_cases hz : y = 0
  · exact ⟨0,mem_closedBall_self zero_le_one,by simp [medianProfile,hz]⟩
  have hn := norm_pos_iff.mpr hz
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hz
  have hs : ‖y‖/R ≤ 1 := (div_le_one hr).mpr (mem_closedBall_zero_iff.mp hy)
  refine ⟨(‖y‖/R)^d • (‖y‖⁻¹ • y),?_,?_⟩
  · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),hu,mul_one]
    exact pow_le_one₀ (by positivity) hs
  rw [medianProfile_ray hd hu (by positivity),mul_div_cancel₀ _ hr.ne',smul_inv_smul₀ hn.ne']
end P21481
