import P21481.RankOneDiameterLower
import P21481.PowerUpperOfLog
import P21481.SplitDiameterLogUpper
import P21481.SectionPlaneRotation
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem plane_frame_product {d : ℕ} [NeZero d] {L : E ≃ₗ[ℝ] E} (hd : d = 2)
    (p : PrincipalFrame L d) (k : Fin d) (hk : k.val = 1) :
    volumeFactor L = p.l 0 * p.l k := by
  subst d
  have h : k = 1 := Fin.ext hk
  rw [p.product,Fin.prod_univ_two,h]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem plane_short_length (hd : Module.finrank ℝ E = d) (hd2 : d = 2)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : k.val = 1)
    (hs : AxisSplitting u.f L p k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ t : ℝ in atTop, (p t).l k ≤ C*t^δ := by
  obtain ⟨C,hC,hvol⟩ := split_subpower_volume hd u hu L a hf p k (by omega) hs hδ
  obtain ⟨c,hc,_,_,_,_,he,_⟩ := hs
  let ω := μ.real (ball (0:E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  refine ⟨C/(c*ω),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hvol,he] with t ht hv h
  rw [hk,pow_one] at hv
  have hB : 0 < 2*(Module.finrank ℝ E:ℝ) := by rw [hd,hd2]; norm_num
  have hb := (frame_volume_bounds μ (L t) hB (hf t ht).1 (hf t ht).2).1.trans hv
  rw [plane_frame_product hd2 (p t) k hk] at hb
  have h0 := h.1 0 (by change (0 : Fin d).val < k.val; simp [hk])
  have hp := u.section_diameter_positive le_rfl hu t ht
  have ha := mul_le_mul_of_nonneg_right h0 (mul_pos ((p t).pos k) hω).le
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hc hω)]
  apply (mul_le_mul_iff_left₀ hp).mp
  unfold ω at *
  linarith only [ha,hb]
end P21481
