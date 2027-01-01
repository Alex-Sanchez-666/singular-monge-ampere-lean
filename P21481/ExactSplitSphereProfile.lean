import P21481.SphereProfileOfRoundCharts
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem exact_split_sphere_profile
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (u : EntirePotential μ) (hu : u.Pinched 0)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) (hk : 0 < k.val) (hs : AxisSplitting u.f L p k)
    (V : Submodule ℝ E) (hv : Module.finrank ℝ V = k.val)
    (hlim : Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection)) :
    TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k.val:ℝ))) atTop := by
  obtain ⟨X,hr,hX⟩ := split_chart_limit alex bl bm' bm rfl u L a hf p k hs hu hk V hlim
  exact sphere_profile_of_round_charts V hv hk u.convex u.nonneg u.zero
    (u.section_diameter_positive (by norm_num) hu) hr hX

end P21481
