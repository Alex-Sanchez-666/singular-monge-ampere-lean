import P21481.SchauderProfile
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {a K c r : ℝ} {B : E →L[ℝ] E}

theorem schProfile_integrable (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v) :
    Integrable (schProfile c B) μ := by
  apply (schProfile_smooth c B).continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hv (schProfile_zero hl h.le)

theorem schProfile_mass (ha : 0 < a) (hk : 0 < K)
    (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad (K^2/a) B v)
    (hu : ∀ v, ⟪B v,v⟫ ≤ ‖v‖ ^ 2 / a) :
    0 < μ.real (ball (0:E) (a/(2*K))) ∧
    μ.real (ball (0:E) (a/(2*K))) ≤ ∫ v, schProfile (K^2/a) B v ∂μ := by
  constructor
  · exact ENNReal.toReal_pos (measure_ball_pos μ _ (by positivity)).ne'
      (measure_ball_lt_top.ne)
  let s := ball (0:E) (a/(2*K))
  calc
    _ = ∫ _ in s, (1:ℝ) ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_one]
    _ = ∫ v in s, schProfile (K^2/a) B v ∂μ := by
      apply setIntegral_congr_fun measurableSet_ball
      intro v hv
      exact (schProfile_one ha hk hl hu (by simpa using
        (mem_ball.mp hv).le : ‖v‖ ≤ a/(2*K))).symm
    _ ≤ _ := setIntegral_le_integral (schProfile_integrable μ hl)
      (Eventually.of_forall fun _ => schCut.nonneg)

end P21481
