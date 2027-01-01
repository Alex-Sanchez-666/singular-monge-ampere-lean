import P21481.FrameTailSmall
import P21481.EntireRankUpper
import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem frame_tail_no_ball (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    {B r b δ : ℝ} (hB : 0 < B) (hr : 0 < r) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ η > (0:ℝ), ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
      (k : Fin d), 0 < k.val → p.l k / p.l 0 ≤ η →
      ∀ {t : ℝ}, 0 < t → ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) →
      L ⁻¹' sectionAt univ u.f t ⊆ closedBall (0:E) B →
      ∀ z : E, ¬ ball z δ ⊆ slopeImage univ (fun x => u.f (T x)/t) (r • shortTail p.v k.val b) := by
  obtain ⟨M,hM,H⟩ := entire_rank_upper μ u hu hB
  let V := μ.real (ball (0:E) δ)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ hδ).ne' measure_ball_ne_top
  let w := (M+1)/V
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨η,hη,htail⟩ := frame_tail_small μ hd hb (inv_pos.mpr (mul_pos hw hr))
  refine ⟨η,hη,?_⟩
  intro L p k hk hg t ht T hp hout z hz
  let G := shortTail p.v k.val b
  have ho : IsOpen G := tail_open _ _ _
  have hm : MeasurableSet (r • G) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image.mpr ho.measurableSet
  have h1 := H ht L T hp hout _ hm w hw (by
    rw [rank_dilation μ T hr ho.measurableSet,← mul_assoc,← ENNReal.ofReal_mul hw.le]
    apply (mul_le_mul_of_nonneg_left (htail p k hk hg ht T hp) bot_le).trans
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
