import P21481.Liouville
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_nonradial_split (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) (hu : u.Pinched 0)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) : HasAxisSplit u.f := by
  have hd' : 1 < Module.finrank ℝ E := by omega
  obtain ⟨ξ,hξ,_,e,he,C,_,h⟩ := normalized_preliminary μ dir cmp reg sch modulus spec ae be bm hd'
  obtain ⟨b,hb,hs⟩ := axis_splitting (μ:=μ) alex bl bm' bm hd' hξ.1
  rcases h 0 ⟨le_rfl,he.le⟩ u hu with hr|⟨hv,_⟩
  · have ha : RadialEstimate u.f ((1:ℝ) • modelRadial (Module.finrank ℝ E)
        (μ.real (ball (0:E) 1))) 0 := by
      rw [one_smul]
      simpa only [RadialEstimate,mul_zero,one_div] using hr
    have heq := (radial_exact_profile u.convex u.zero one_pos
      (inv_pos.mp (ball_density_pos μ)) ha).1
    obtain ⟨x,y,hxy,hne⟩ := hn
    exact (hne (by rw [heq]; simp [modelRadial,hxy])).elim
  exact hs 0 ⟨le_rfl,hb.le⟩ u hu hv

end
end P21481
