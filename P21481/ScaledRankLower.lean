import P21481.RankLower
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

theorem scaled_rank_lower (hu : ContinuousOn u (closedBall (0:E) q.R))
    (h0 : u 0 = 0) (hma : ComparableMA μ (closedBall (0:E) q.R) u) :
    ∃ m : ℝ, 0 < m ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ G ⊆ ball (0:E) 1, MeasurableSet G → ∀ w : ℝ, 0 ≤ w →
      ENNReal.ofReal w * singularRadialMeasure μ (T '' ball (0:E) 1) ≤
        singularRadialMeasure μ (T '' G) →
      ENNReal.ofReal (m*(r*w)) ≤ μ (rankSlopes q n T (r • G)) := by
  obtain ⟨m,hm,H⟩ := rank_lower q hu h0 hma
  refine ⟨m,hm,?_⟩
  intro r hr
  filter_upwards [H r hr] with n hn
  intro T hp G hG hme w hw h
  apply hn T hp _ _ _ _ (by positivity)
  · rw [rank_dilation μ T hr hme,ENNReal.ofReal_mul hr.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left h bot_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
    have hy' := hG hy
    rw [mem_ball,dist_zero_right] at hy' ⊢
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hy'
  exact (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image.mpr hme
end P21481
