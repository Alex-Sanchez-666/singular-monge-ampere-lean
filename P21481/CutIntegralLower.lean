import P21481.LowerCutoffFatou
import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

theorem cutIntegral_lower {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (R : E → ℝ≥0∞) (A : ℕ → Set E)
    (ha : ∀ i, MeasurableSet (A i))
    (hin : ∀ θ : E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R θ → ∀ᶠ i in atTop, r • θ ∈ A i)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    cutIntegral α R f ≤ liminf (fun i => ∫⁻ x in A i, f x ∂ρ) atTop := by
  obtain ⟨g,hg,he,hl⟩ := lower_cutoff_fatou ρ A ha hf
  apply le_trans _ hl
  rw [h.2.2.2 _ hg]
  apply lintegral_mono
  intro θ
  apply lintegral_mono_ae
  filter_upwards [ae_off_radius (R θ)] with r hr
  by_cases hi : ENNReal.ofReal r < R θ
  · rw [indicator_of_mem (show r ∈ {t : ℝ | ENNReal.ofReal t < R θ} from hi),
      he _ (hin θ r hr.1 hi)]
  rw [indicator_of_notMem (show r ∉ {t : ℝ | ENNReal.ofReal t < R θ} from hi)]
  exact bot_le

end P21481
