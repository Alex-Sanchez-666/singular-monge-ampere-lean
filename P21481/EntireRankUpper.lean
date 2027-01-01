import P21481.MassRatio
import P21481.EntireMassBounds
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

omit [Nontrivial E] in
theorem entire_rank_upper (u : EntirePotential μ) (hu : u.Pinched (1/2))
    {B : ℝ} (hB : 0 < B) :
    ∃ M > (0:ℝ), ∀ {t : ℝ}, 0 < t → ∀ L T : E ≃ₗ[ℝ] E,
      (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) →
      L ⁻¹' sectionAt univ u.f t ⊆ closedBall (0:E) B →
      ∀ A : Set E, MeasurableSet A → ∀ w : ℝ, 0 < w →
      ENNReal.ofReal w * singularRadialMeasure μ (T '' A) ≤
        singularRadialMeasure μ (T '' ball (0:E) 1) →
      ENNReal.ofReal w * μ (slopeImage univ (fun x => u.f (T x)/t) A) ≤ ENNReal.ofReal M := by
  let c : ℝ := 1-1/2
  let C : ℝ := 1+1/2
  have hc : 0 < c := by norm_num [c]
  have hC : 0 < C := by norm_num [C]
  let s := 1/(B+1)
  have hs : 0 < s := by unfold s; positivity
  let V := μ.real (closedBall (0:E) B)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨C/(c*s)*(V+1),by positivity,?_⟩
  intro t ht L T hp ho A hm w hw h
  have hcomp (G : Set E) (hg : MeasurableSet G) :
      ENNReal.ofReal c * singularRadialMeasure μ (T '' G) ≤
        ENNReal.ofReal (volumeFactor L) * μ (slopeImage univ (fun z => u.f (T z)/t) G) ∧
      ENNReal.ofReal (volumeFactor L) * μ (slopeImage univ (fun z => u.f (T z)/t) G) ≤
        ENNReal.ofReal C * singularRadialMeasure μ (T '' G) := by
    have hh : MeasurableSet (T '' G) := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hg
    have h' := hu (T '' G) hh
    rw [u.mass _ hh,slope_volume_transform μ T L ht hp,preimage_univ] at h'
    exact h'
  have hsec := sectionAt_coord_change T L ht hp univ u.f 1
  rw [mul_one,preimage_univ] at hsec
  rw [← hsec] at ho
  have hsub : slopeImage univ (fun z => u.f (T z)/t) (ball (0:E) s) ⊆ closedBall (0:E) B :=
    slopeImage_small_ball (fun z _ => div_nonneg (u.nonneg _) ht.le) (subset_univ _) hB ho
  have hratio : ENNReal.ofReal (s*w) * singularRadialMeasure μ (T '' A) ≤
      singularRadialMeasure μ (T '' ball (0:E) s) := by
    rw [rank_ball_dilation μ T hs,ENNReal.ofReal_mul hs.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left h bot_le
  have h1 := mass_ratio hc hC (volumeFactor_pos L) (by positivity)
    (hcomp _ measurableSet_ball).1 (hcomp A hm).2 hratio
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
