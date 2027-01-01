import P21481.TwoAxisMap
import P21481.TwoAxisRankBound
import P21481.TwoAxisMass
import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem two_axis_gain (hd : Module.finrank ℝ E = d) (hd' : 2 < d)
    {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d) {t R r a : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (hl : ∀ i : Fin d, i.val < 2 → R ≤ p.l i)
    {G : Set E} (hg : MeasurableSet G) (hs : ∀ x ∈ G, ‖x‖ < r)
    (hf : ∀ x ∈ G, t/R*r < a*‖T x‖) :
    ENNReal.ofReal ((2:ℝ)^(1-(d:ℝ))/a/r) * singularRadialMeasure μ (T '' G) ≤
      singularRadialMeasure μ (T '' ball (0:E) 1) := by
  obtain ⟨S,hS,he⟩ := two_axis_map hd hd' p.v ha
  let W := longPlane p.v 2
  have hz : (0:E) ∉ G := by
    intro h
    have h' := hf 0 h
    rw [map_zero,norm_zero,mul_zero] at h'
    exact h'.not_ge (by positivity)
  have hsub : S '' G ⊆ ball (0:E) r := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff,he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg (sub_nonneg.mpr ha')]
    have H := mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le x) (sub_nonneg.mpr ha')
    change a * ‖x‖ + (1-a) * ‖W.starProjection x‖ < r
    linarith [hs x hx]
  have hc (x) (hx : x ∈ G) : ‖T (S x)‖ ≤ 2*a*‖T x‖ := by
    rw [he,map_add,map_smul,map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg (sub_nonneg.mpr ha')]
    have h := (two_axis_rank_bound p ht hR hp hl x).trans
      ((mul_le_mul_of_nonneg_left (hs x hx).le (div_pos ht hR).le).trans (hf x hx).le)
    change a * ‖T x‖ + (1-a) * ‖T (W.starProjection x)‖ ≤ _
    change ‖T (W.starProjection x)‖ ≤ _ at h
    linarith [mul_nonneg ha.le (norm_nonneg (T (W.starProjection x)))]
  have h := (two_axis_mass μ hd hd'.le T S hg hz ha hS hc).trans
    (measure_mono (image_mono (f:=T) hsub))
  rw [rank_ball_dilation μ T hr] at h
  have hh := mul_le_mul_of_nonneg_left h (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal r⁻¹)
  rwa [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one,
    one_mul,← div_eq_inv_mul] at hh

end P21481
