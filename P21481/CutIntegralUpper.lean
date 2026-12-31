import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

theorem cutIntegral_upper {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (R : E → ℝ≥0∞) {D : Set E}
    (hd : MeasurableSet D) (hout : ∀ θ : E, ∀ r : ℝ, 0 < r → R θ < ENNReal.ofReal r → r • θ ∈ D)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in Dᶜ, f x ∂ρ) ≤ cutIntegral α R f := by
  rw [← lintegral_indicator hd.compl,h.2.2.2 _ (hf.indicator hd.compl)]
  apply lintegral_mono
  intro θ
  apply lintegral_mono_ae
  filter_upwards [ae_off_radius (R θ)] with r hr
  rcases lt_or_gt_of_ne hr.2 with hi|hi
  · rw [indicator_of_mem (show r ∈ {t : ℝ | ENNReal.ofReal t < R θ} from hi)]
    by_cases hx : r • θ ∈ Dᶜ
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    exact bot_le
  rw [indicator_of_notMem (show r • θ ∉ Dᶜ from fun hn => hn (hout θ r hr.1 hi))]
  exact bot_le

end P21481
