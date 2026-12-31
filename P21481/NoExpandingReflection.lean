import P21481.ExpandingWeightBound
import P21481.RadialOpen
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open scoped ENNReal

theorem no_expanding_reflection (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : E ≃ₗᵢ[ℝ] E) {t : ℝ} (ht : 1 < t) (b : E)
    {w : E → ℝ≥0∞} (hm : Measurable w) {H L B : Set E}
    (ho : IsOpen H) (hb : Bornology.IsBounded H) (hz : (0:E) ∉ H)
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞)
    (hl : (∫⁻ p in L, w p ∂μ) = d * singularRadialMeasure μ (S '' H))
    (hu : (∫⁻ p in B, w p ∂μ) = d * singularRadialMeasure μ H)
    (h : ∀ p ∈ L, t • S p + b ∈ B ∧ w p ≤ w (t • S p + b)) :
    ¬ H.Nonempty := by
  intro hn
  have hr := radial_map_isometry μ S
  rw [isometry_haar_map μ S] at hr
  have he := congrArg (fun ν : Measure E => ν (S '' H)) hr
  change (singularRadialMeasure μ).map S (S '' H) = singularRadialMeasure μ (S '' H) at he
  rw [(show MeasurableEmbedding S from S.toHomeomorph.measurableEmbedding).map_apply,Set.preimage_image_eq _ S.injective] at he
  have hi := expanding_weight_bound μ S (zero_lt_one.trans ht) b hm h
  rw [hl,hu,← he] at hi
  obtain ⟨hp,hf⟩ := radial_open_finite μ ho hn hz hb
  have ha := ENNReal.toReal_pos (mul_ne_zero hd.ne' hp.ne') (ENNReal.mul_ne_top hd' hf)
  have hk := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hd' hf)) hi
  have ht' : 1 < t ^ Module.finrank ℝ E := one_lt_pow₀ ht Module.finrank_pos.ne'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_lt_one.trans ht').le)] at hk ha
  exact (mul_lt_of_lt_one_left ha (inv_lt_one_of_one_lt₀ ht')).not_ge hk

end P21481
