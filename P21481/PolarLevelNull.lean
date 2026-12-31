import P21481.BodyGainRadial
import P21481.BodyGainRank
import P21481.AngularRepresentation
open TopologicalSpace MeasureTheory Metric Set Filter
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem polar_level_null {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (K : NonemptyCompacts E) {v : ℝ} (hv : 0 < v) :
    ρ {x | bodyGain K x 0 = v} = 0 := by
  have hm : MeasurableSet {x | bodyGain K x 0 = v} :=
    (bodyGain_rank_continuous K 0).measurable (measurableSet_singleton v)
  rw [← lintegral_indicator_one hm,h.2.2.2 _ (measurable_one.indicator hm)]
  have hz (θ : E) :
      (∫⁻ r in Ioi (0:ℝ), {x | bodyGain K x 0 = v}.indicator (1 : E → ℝ≥0∞) (r • θ)) = 0 := by
    have hn : ∀ᵐ r : ℝ ∂volume, r ≠ v / bodyGain K θ 0 := by
      rw [ae_iff]
      simp
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0:ℝ)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_Ioi] with r hr hp
    apply indicator_of_notMem
    intro he
    change bodyGain K (r • θ) 0 = v at he
    rw [bodyGain_radial K θ (le_of_lt hp) 0,sub_zero] at he
    have hb : bodyGain K θ 0 ≠ 0 := by
      intro hb
      rw [hb,mul_zero] at he
      exact hv.ne he
    exact hr ((eq_div_iff hb).mpr he)
  simp_rw [hz]
  exact lintegral_zero

end P21481
