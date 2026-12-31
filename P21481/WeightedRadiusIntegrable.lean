import P21481.CutoffProductAE
import P21481.AngularLossUpper
import P21481.AngularUnitAE
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_radius_integrable {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (K : NonemptyCompacts E) {R : E → ℝ≥0∞}
    (hm : Measurable R) (hf : (∫⁻ θ, R θ ^ 2 ∂α) ≠ ∞) :
    Integrable (fun θ => bodyGain K θ 0 * (R θ).toReal ^ 2) α := by
  have hi : Integrable (fun θ => (R θ).toReal ^ 2) α := by
    simpa only [ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top (hm.pow_const 2).aemeasurable hf
  have hc := bodyGain_rank_continuous K 0
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:E) 1).bddAbove_image hc.norm.continuousOn
  apply hi.bdd_mul (c := C) hc.aestronglyMeasurable
  filter_upwards [angular_unit_ae h] with θ hθ
  exact hC ⟨θ,by simpa [mem_sphere] using hθ,rfl⟩

end P21481
