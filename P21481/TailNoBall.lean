import P21481.RankUpper
import P21481.TailSmall
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (q : SectionBlowup u d)

theorem tail_no_ball (hd : Module.finrank ℝ E = d)
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z)
    (hma : ComparableMA μ (closedBall (0:E) q.R) u)
    {r b δ : ℝ} (hr : 0 < r) (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      ∀ z : E, ¬ ball z δ ⊆ rankSlopes q n T (r • shortTail (q.p n).v q.k b) := by
  obtain ⟨M,hM,H⟩ := rank_upper q hn hma
  let V := μ.real (ball (0:E) δ)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ hδ).ne' measure_ball_ne_top
  let w := (M+1)/V
  have hw : 0 < w := by unfold w; positivity
  filter_upwards [H r hr,tail_small μ q hd hb (inv_pos.mpr (mul_pos hw hr))] with n h ht
  intro T hp z hz
  let G := shortTail (q.p n).v q.k b
  have ho : IsOpen G := tail_open _ _ _
  have hs : r • G ⊆ ball (0:E) r := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hy.1
  have hm : MeasurableSet (r • G) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image.mpr ho.measurableSet
  have h1 := h T hp _ hs hm w hw (by
    rw [rank_dilation μ T hr ho.measurableSet,← mul_assoc,← ENNReal.ofReal_mul hw.le]
    apply (mul_le_mul_of_nonneg_left (ht T hp) bot_le).trans
    rw [← mul_assoc,← ENNReal.ofReal_mul (mul_pos hw hr).le,
      mul_inv_cancel₀ (mul_pos hw hr).ne',ENNReal.ofReal_one,one_mul])
  have hh := (mul_le_mul_of_nonneg_left (measure_mono hz) bot_le).trans h1
  rw [μ.addHaar_ball_center z δ] at hh
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw.le,ENNReal.toReal_ofReal hM.le] at h2
  change w*V ≤ M at h2
  unfold w at h2
  rw [div_mul_cancel₀ _ hV.ne'] at h2
  linarith
end P21481
