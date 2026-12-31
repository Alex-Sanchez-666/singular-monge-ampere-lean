import P21481.AngularUnitAE
import P21481.CutMass
import P21481.CutIntegral
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem AngularRepresentation.locallyFinite {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) : IsLocallyFiniteMeasure ρ := by
  constructor
  intro x
  let R := ‖x‖ + 1
  have hr : 0 < R := by unfold R; positivity
  refine ⟨ball (0:E) R,isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by unfold R; linarith)),?_⟩
  have he : ρ (ball (0:E) R) = ∫⁻ _ : E, ENNReal.ofReal R ∂α := by
    rw [← setLIntegral_one,← lintegral_indicator measurableSet_ball,
      h.2.2.2 _ (measurable_const.indicator measurableSet_ball)]
    apply lintegral_congr_ae
    filter_upwards [angular_unit_ae h] with θ hθ
    apply Eq.trans _ (ray_cut_mass (ENNReal.ofReal R))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hpos
    have ht : r • θ ∈ ball (0:E) R ↔ ENNReal.ofReal r < ENNReal.ofReal R := by
      rw [mem_ball_zero_iff,norm_smul,hθ,mul_one,Real.norm_eq_abs,
        abs_of_pos (show 0 < r from hpos),ENNReal.ofReal_lt_ofReal_iff hr]
    simp only [indicator,mem_ofPred_eq,ht]
  rw [he,lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h.2.1)

end P21481
