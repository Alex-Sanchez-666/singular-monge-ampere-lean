import P21481.AngularRepresentation
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def cutIntegral (α : Measure E) (R : E → ℝ≥0∞) (f : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ r in Ioi (0:ℝ),
    {t : ℝ | ENNReal.ofReal t < R θ}.indicator (fun t => f (t • θ)) r ∂volume ∂α

theorem ae_off_radius (R : ℝ≥0∞) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), 0 < r ∧ ENNReal.ofReal r ≠ R := by
  have hn : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ R.toReal := by
    simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hn] with r hr hn'
  refine ⟨hr,fun h => hn' ?_⟩
  rw [← h,ENNReal.toReal_ofReal (le_of_lt (show 0 < r from hr))]

end P21481
