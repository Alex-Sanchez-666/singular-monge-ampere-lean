import P21481.EllipsoidComparison
import P21481.MassGeometry
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Quantitative two-sided mass bounds, before dividing by constants.
Only the two normalized sections and ball comparisons enter. -/
theorem normal_mass_bounds (T L B : E ≃ₗ[ℝ] E) {s t M c C : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) (hBT : ∀ x : E, B (T x) = s • x)
    {D : Set E} {u : E → ℝ} {a : E}
    (hk : IsCompact (T ⁻¹' D)) (hu : ContinuousOn (fun z => u (T z)/t) (T ⁻¹' D))
    (hn : ∀ z ∈ D, 0 ≤ u z) (hu0 : u 0 = 0)
    (hD : T '' ball (0:E) 3 ⊆ D)
    (hinner : closedBall a 1 ⊆ L ⁻¹' sectionAt D u t)
    (houter : L ⁻¹' sectionAt D u t ⊆ closedBall (0:E) M)
    (hb : ∀ r : ℝ, 0 < r → r ≤ 3 →
      ENNReal.ofReal c * singularRadialMeasure μ (T '' ball (0:E) r) ≤
      μ (slopeImage D u (T '' ball 0 r)) ∧
      μ (slopeImage D u (T '' ball 0 r)) ≤
        ENNReal.ofReal C * singularRadialMeasure μ (T '' ball (0:E) r)) :
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    ENNReal.ofReal c * (ENNReal.ofReal (1/(M+1)) * P) ≤
      ENNReal.ofReal (volumeFactor L) * μ (closedBall (0:E) M) ∧
    ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal 3 * P) := by
  have hball : ball (0:E) 1 ⊆ T ⁻¹' D := by
    intro x hx
    exact hD ⟨x,ball_subset_ball (by norm_num : (1:ℝ) ≤ 3) hx,rfl⟩
  have hsec := sectionAt_coord_change T L ht hpair D u 1
  rw [mul_one] at hsec
  rw [← hsec] at hinner houter
  have hp : 0 < 1/(M+1) := by positivity
  have hr : 1/(M+1) ≤ 3 := (div_le_iff₀ (by positivity : 0 < M+1)).mpr (by linarith)
  have hsmall := slopeImage_small_ball
    (u:=fun z => u (T z)/t) (fun z hz => div_nonneg (hn _ hz) ht.le) hball hM houter
  have hlarge := normal_mass_slope_ball hk hu (hball (mem_ball_self one_pos))
    (by simp [hu0]) hinner
  constructor
  · exact (normalized_ball_comparison μ T L B ht hs hp hpair hBT (hb _ hp hr)).1.trans
      (mul_le_mul_of_nonneg_left (measure_mono hsmall) bot_le)
  · rw [← μ.addHaar_ball_center a (1/2)]
    exact (mul_le_mul_of_nonneg_left (measure_mono hlarge) bot_le).trans
      (normalized_ball_comparison μ T L B ht hs (by norm_num : (0:ℝ) < 3)
        hpair hBT (hb 3 (by norm_num) le_rfl)).2
end P21481
