import P21481.AxisSplitting
import P21481.RadialOfNoLoss
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [NeZero (Module.finrank ℝ E)]

/-- In the exact equation, nonradiality alone forces a splitting.
Without a split, every positive volume loss exponent would be impossible. -/
theorem exact_nonradial_split (μ : Measure E) [μ.IsAddHaarMeasure]
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) (u : EntirePotential μ)
    (hu : u.ν = singularRadialMeasure μ)
    (hn : u.f ≠ modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1))) :
    HasAxisSplit u.f := by
  have hp : u.Pinched 0 := by
    intro S _
    simp [hu]
  by_contra h
  apply hn
  apply radial_of_no_loss μ ae be bm hd u hp
  intro ξ hx hl
  obtain ⟨e,he,hs⟩ := axis_splitting (μ:=μ) alex bl bm' bm hd hx
  exact h (hs 0 ⟨le_rfl,he.le⟩ u hp hl)

end P21481
