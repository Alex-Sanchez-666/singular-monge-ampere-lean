import P21481.FrameTailPacking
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

theorem frame_tail_small (hd : Module.finrank ℝ E = d) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
      (k : Fin d), 0 < k.val → p.l k / p.l 0 ≤ η →
      ∀ {t : ℝ}, 0 < t → ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) →
      singularRadialMeasure μ (T '' shortTail p.v k.val b) ≤
      ENNReal.ofReal ε * singularRadialMeasure μ (T '' ball (0:E) 1) := by
  let c := (2:ℝ)^(1-(d:ℝ))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (ε*c))
  have h1 : 1 ≤ ENNReal.ofReal ε * ((N:ℝ≥0∞) * ENNReal.ofReal c) := by
    have hh : 1 ≤ ε*((N:ℝ)*c) := by
      rw [mul_left_comm]
      exact ((div_lt_iff₀ (mul_pos he hc)).mp hN).le
    have h := ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_one,ENNReal.ofReal_mul he.le,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast] at h
  refine ⟨(min b 1)^N * min b 1,by positivity,?_⟩
  intro L p k hk hg t ht T hp
  have H := frame_tail_packing μ hd (lt_min hb zero_lt_one) (min_le_right b 1) N p k hk hg ht T hp
  have hs : shortTail p.v k.val b ⊆ shortTail p.v k.val (min b 1) := by
    rintro x ⟨hx,i,hi,hh⟩
    exact ⟨hx,i,hi,(min_le_left _ _).trans_lt hh⟩
  apply (measure_mono (image_mono (f:=T) hs)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left H (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal ε))
  rw [← mul_assoc (N:ℝ≥0∞),← mul_assoc]
  exact le_mul_of_one_le_left bot_le h1
end P21481
