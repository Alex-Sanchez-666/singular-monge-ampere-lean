import P21481.BallLaw
import P21481.MedianProfileBall
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem medianProfile_inverse (n : ℕ) (y : E) :
    medianProfile (n+1) 1 (ballRank n y) = y := by
  by_cases hy : y = 0
  · simp [hy,ballRank,medianProfile]
  have hn := norm_pos_iff.mpr hy
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hy
  have he : ballRank n y = ‖y‖^(n+1) • (‖y‖⁻¹ • y) := by
    rw [ballRank,smul_smul,pow_succ,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
  rw [he,medianProfile_ray (Nat.succ_pos _) hu hn.le,one_mul,smul_inv_smul₀ hn.ne']

theorem median_unit_law {n : ℕ} (he : Module.finrank ℝ E = n+1) :
    (rankLaw μ).map (medianProfile (n+1) 1) = ProbabilityTheory.cond μ (ball 0 1) := by
  let B := ball (0:E) 1
  have hb : Bornology.IsBounded B := isBounded_ball
  have h0 : ballInverse n (0:E) = 0 := by simp [ballInverse]
  have hn : ∀ y ∈ B, 0 ≤ ballInverse n y := by intros; unfold ballInverse; positivity
  have hc := support_conjugate_convex hb h0 hn
  have h : medianProfile (n+1) 1 =ᵐ[rankLaw μ] gradient (supportConjugate B (ballInverse n)) := by
    filter_upwards [show ∀ᵐ x ∂rankLaw μ, x ∈ B from ae_restrict_mem measurableSet_ball,
      rank_differentiable_ae μ hc] with x hx hd
    obtain ⟨y,hy,rfl⟩ := (show x ∈ ballRank n '' B by rw [ballRank_image]; exact hx)
    rw [medianProfile_inverse]
    exact (gradient_eq_slope isOpen_ball (ballRank_maps n hy) hd
      (support_conjugate_pair hb h0 hn hy (ballRank_support n y)).2).symm
  rw [Measure.map_congr h,ball_gradient_law μ he]
  have heq : (fun y => ENNReal.ofReal (B.indicator (fun _ => (μ.real B)⁻¹) y)) =
      B.indicator (fun _ => (μ B)⁻¹) := by
    funext y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy,indicator_of_mem hy,measureReal_def,show B = ball (0:E) 1 from rfl,ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top),
        ENNReal.ofReal_toReal measure_ball_ne_top]
    simp [hy]
  rw [heq,withDensity_indicator measurableSet_ball,withDensity_const]
  rfl
end P21481
