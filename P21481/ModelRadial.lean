import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def modelRadial (d : ℕ) (ω : ℝ) (x : E) : ℝ :=
  (1 / ω) ^ ((d:ℝ)⁻¹) * ‖x‖ ^ (1 + (d:ℝ)⁻¹) / (1 + (d:ℝ)⁻¹)

theorem model_radial_at_rank (n : ℕ) {ω : ℝ} (hω : 0 < ω) (y : E) :
    modelRadial (n+1) ω (ω • ballRank n y) =
      ⟪ω • ballRank n y,y⟫ - ω * ballInverse n y := by
  have hp : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  have he : (1/ω) ^ ((↑(n+1:ℕ):ℝ)⁻¹) * ‖ω • ballRank n y‖ ^ ((↑(n+1:ℕ):ℝ)⁻¹) = ‖y‖ := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _),norm_smul,Real.norm_of_nonneg hω.le,
      ballRank_norm,← mul_assoc,one_div,inv_mul_cancel₀ hω.ne',one_mul,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)]
  unfold modelRadial
  rw [add_comm (1:ℝ) ((↑(n+1:ℕ):ℝ)⁻¹),Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by positivity),
    Real.rpow_one,← mul_assoc,he,norm_smul,Real.norm_of_nonneg hω.le,ballRank_norm,
    real_inner_smul_left,ballRank,real_inner_smul_left,real_inner_self_eq_norm_sq,ballInverse,
    pow_succ ‖y‖ (n+1),pow_succ ‖y‖ n]
  push_cast
  field_simp
  ring

end P21481
