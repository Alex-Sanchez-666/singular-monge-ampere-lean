import P21481.RealizeFast
import P21481.ExactDensity
import P21481.RescaleFastAlternative
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NeZero (Module.finrank ℝ E)]

theorem realize_fast_density
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (hst : BallAlexandrovStability (volume : Measure E))
    (hdir : AlexandrovDirichlet (volume : Measure E))
    (hcmp : AlexandrovZeroComparison (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k)
    (hk : 0 < k) (hd : k < Module.finrank ℝ E) {D : ℝ} (hD : 0 < D) :
    ∃ v : EntirePotential (volume : Measure E),
      v.ν = ENNReal.ofReal D • singularRadialMeasure volume ∧
      TendstoLocallyUniformly (fun R : ℝ => fun x => v.f (R • x) / sphereMaximum v.f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop := by
  obtain ⟨u,hu,_,hl,_⟩ := realize_fast ae be alex bl bm' bm hw hst hdir hcmp V hv hk hd
  obtain ⟨v,hm,he⟩ := exact_density volume hD u hu
  refine ⟨v,hm,?_⟩
  rw [he]
  exact rescale_profile (Real.rpow_pos_of_pos hD _)
    (continuousOn_univ.mp (u.convex.continuousOn isOpen_univ)) hl

end P21481
