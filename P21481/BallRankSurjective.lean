import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ball_rank_surjective (n : ℕ) : Function.Surjective (ballRank (E := E) n) := by
  intro x
  by_cases h : x = 0
  · exact ⟨0,by simp [h,ballRank]⟩
  let t := ‖x‖ ^ ((↑(n+1):ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have he : t^(n+1) = ‖x‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero n)
  let w := t • (‖x‖⁻¹ • x)
  have hw : ‖w‖ = t := by
    simp [w,norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  refine ⟨w,?_⟩
  rw [ballRank,hw]
  unfold w
  rw [smul_smul,← pow_succ,he,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem scaled_ball_slope (n : ℕ) {ω : ℝ} (hω : 0 < ω) (y : E) :
    ω • ballRank n y ∈ slopes univ (fun z => ω * ballInverse n z) y := by
  intro z hz
  rw [real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left (ballRank_support (X := univ) n y z hz) hω.le]

end P21481
