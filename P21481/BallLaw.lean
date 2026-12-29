import P21481.BallDensity
import P21481.BallSupport
import P21481.InverseConstruction
open MeasureTheory
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E]

theorem ball_gradient_law {n : ℕ} (he : Module.finrank ℝ E = n+1) :
    (rankLaw μ).map (gradient (supportConjugate (ball (0:E) 1) (ballInverse n))) =
      μ.withDensity (fun y => ENNReal.ofReal
        ((ball (0:E) 1).indicator (fun _ => (μ.real (ball (0:E) 1))⁻¹) y)) := by
  let B := ball (0:E) 1
  let A := B \ {0}
  have hB : Bornology.IsBounded B := isBounded_ball
  have h0 : ballInverse n (0:E) = 0 := by simp [ballInverse]
  have hn : ∀ y ∈ B, 0 ≤ ballInverse n y := by intros; unfold ballInverse; positivity
  have hcov : ∀ᵐ x ∂rankLaw μ, x ∈ ballRank n '' A := by
    apply rank_coverage_off_subspace μ ⊥ bot_ne_top
    intro x hx hz
    obtain ⟨y,hy,rfl⟩ := (show x ∈ ballRank n '' B by rw [ballRank_image]; exact hx)
    refine ⟨y,⟨hy,?_⟩,rfl⟩
    rintro rfl
    simp [ballRank] at hz
  have hm : MeasurableSet A := measurableSet_ball.diff (measurableSet_singleton _)
  rw [constructed_gradient_law μ (support_conjugate_convex hB h0 hn) hm
    (fun y hy => ballJac_deriv n hy.2) (ballRank_injective n).injOn
    (fun _ hy => ballRank_maps n hy.1) hcov
    (fun y hy => (support_conjugate_pair hB h0 hn hy.1 (ballRank_support n y)).2)]
  apply withDensity_congr_ae
  filter_upwards [show ∀ᵐ y ∂μ, y ≠ 0 by simp [ae_iff]] with y hy
  by_cases hb : y ∈ B
  · rw [indicator_of_mem (show y ∈ A from ⟨hb,hy⟩),indicator_of_mem hb,ball_density μ he hy]
  · rw [indicator_of_notMem (show y ∉ A from fun h => hb h.1),indicator_of_notMem hb]
end P21481
