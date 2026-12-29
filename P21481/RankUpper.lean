import P21481.RankLower

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

theorem rank_upper (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ A ⊆ ball (0:E) r, MeasurableSet A → ∀ w : ℝ, 0 < w →
      ENNReal.ofReal w * singularRadialMeasure μ (T '' A) ≤
        singularRadialMeasure μ (T '' ball (0:E) 1) →
      ENNReal.ofReal w * μ (rankSlopes q n T A) ≤ ENNReal.ofReal M := by
  obtain ⟨c,C,hc,hC,H⟩ := rank_comparison q hma
  let B := 2*(d:ℝ)
  have hB : 0 < B := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))
  let s := 1/(B+1)
  have hs : 0 < s := by unfold s; positivity
  let V := μ.real (closedBall (0:E) B)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨C/(c*s)*(V+1),by positivity,?_⟩
  intro r hr
  filter_upwards [H r hr,H s hs,rank_window q one_pos q.radius] with n ha hb hd
  intro T hp A hA hm w hw h
  have ht := (q.heights n).1
  have hsec := sectionAt_coord_change T (q.L n) ht hp (closedBall (0:E) q.R) u 1
  rw [mul_one] at hsec
  have ho : q.L n ⁻¹' sectionAt (closedBall (0:E) q.R) u (q.t n) ⊆ closedBall (0:E) B := by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    have h1 : dist y (q.a n) ≤ d := mem_closedBall.mp (q.outerBall n hy)
    unfold B
    rw [← dist_zero_right]
    linarith [dist_triangle y (q.a n) 0,show dist (q.a n) 0 ≤ d by rw [dist_zero_right]; exact q.center n]
  rw [← hsec] at ho
  have hD : ball (0:E) 1 ⊆ T ⁻¹' closedBall (0:E) q.R :=
    fun x hx => ball_subset_closedBall (hd T hp ⟨x,hx,rfl⟩)
  have hsub : rankSlopes q n T (ball (0:E) s) ⊆ closedBall (0:E) B :=
    slopeImage_small_ball (fun z hz => div_nonneg (hn _ hz) ht.le) hD hB ho
  have hratio : ENNReal.ofReal (s*w) * singularRadialMeasure μ (T '' A) ≤
      singularRadialMeasure μ (T '' ball (0:E) s) := by
    rw [rank_ball_dilation μ T hs,ENNReal.ofReal_mul hs.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left h bot_le
  have h1 := mass_ratio hc hC (volumeFactor_pos (q.L n)) (by positivity)
    (hb T hp _ (Subset.refl _) measurableSet_ball).1 (ha T hp A hA hm).2 hratio
  have h2 := (h1.trans (measure_mono hsub)).trans (show μ (closedBall (0:E) B) ≤
      ENNReal.ofReal (V+1) by
    have hh := ENNReal.ofReal_le_ofReal (show V ≤ V+1 by linarith)
    unfold V at *
    rw [measureReal_def,ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_lt_top.ne] at hh
    exact hh)
  have h3 := mul_le_mul_of_nonneg_left h2 (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal (C/(c*s)))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show C/(c*s)*(c*(s*w)/C) = w by field_simp,← ENNReal.ofReal_mul (by positivity)] at h3
  exact h3
end P21481
