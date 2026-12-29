import P21481.RankComparison
import P21481.RankDilation
import P21481.MassGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

theorem rank_lower (hu : ContinuousOn u (closedBall (0:E) q.R))
    (h0 : u 0 = 0) (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ m : ℝ, 0 < m ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ A ⊆ ball (0:E) r, MeasurableSet A → ∀ w : ℝ, 0 ≤ w →
      ENNReal.ofReal w * singularRadialMeasure μ (T '' ball (0:E) 1) ≤
        singularRadialMeasure μ (T '' A) →
      ENNReal.ofReal (m*w) ≤ μ (rankSlopes q n T A) := by
  obtain ⟨c,C,hc,hC,H⟩ := rank_comparison q hma
  let V := μ.real (ball (0:E) (1/2))
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne' measure_ball_ne_top
  refine ⟨c*V/(3*C),by positivity,?_⟩
  intro r hr
  filter_upwards [H r hr,H 3 (by norm_num)] with n ha hb
  intro T hp A hs hm w hw hwA
  have ht := (q.heights n).1
  have hsec := sectionAt_coord_change T (q.L n) ht hp (closedBall (0:E) q.R) u 1
  rw [mul_one] at hsec
  have hi := q.innerBall n
  rw [← hsec] at hi
  let f := T.toContinuousLinearEquiv.toHomeomorph
  have hball : ball (q.a n) (1/2) ⊆ rankSlopes q n T (ball (0:E) 3) := by
    apply normal_mass_slope_ball _ _ _ _ hi
    · exact f.isCompact_preimage.mpr (isCompact_closedBall _ _)
    · exact (hu.comp f.continuous.continuousOn (fun _ h => h)).div_const _
    · simpa only [mem_preimage,map_zero] using mem_closedBall_self (x:=(0:E)) q.radius.le
    · simp [h0]
  have hB : ENNReal.ofReal V ≤ μ (rankSlopes q n T (ball (0:E) 3)) := by
    unfold V
    rw [measureReal_def,ENNReal.ofReal_toReal measure_ball_ne_top,← μ.addHaar_ball_center (q.a n) (1/2)]
    exact measure_mono hball
  have hratio : ENNReal.ofReal (w/3) * singularRadialMeasure μ (T '' ball (0:E) 3) ≤
      singularRadialMeasure μ (T '' A) := by
    rw [rank_ball_dilation μ T (by norm_num : (0:ℝ)<3),← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact hwA
  have h := mass_ratio hc hC (volumeFactor_pos (q.L n)) (by positivity)
    (ha T hp A hs hm).1 (hb T hp _ (Subset.refl _) measurableSet_ball).2 hratio
  apply le_trans _ h
  rw [show c*V/(3*C)*w = c*(w/3)/C*V by ring,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left hB bot_le
end P21481
