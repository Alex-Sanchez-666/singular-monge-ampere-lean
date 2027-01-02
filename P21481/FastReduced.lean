import P21481.ZeroComparisonProof
import P21481.RealizeFast
import P21481.RealizeFastDensity
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NeZero (Module.finrank ℝ E)]

theorem realize_fast_proved
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (hst : BallAlexandrovStability (volume : Measure E))
    (hdir : AlexandrovDirichlet (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k)
    (hk : 0 < k) (hd : k < Module.finrank ℝ E) :
    ∃ u : EntirePotential (volume : Measure E), u.ν = singularRadialMeasure volume ∧
      OrderedBlocks V u.f ∧
      TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop ∧
      (2 ≤ k → ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ (x : V) (z : Vᗮ),
        a*(1+‖x‖^(1+1/(k:ℝ))+‖z‖) ≤ 1+u.f ((x:E)+(z:E)) ∧
        1+u.f ((x:E)+(z:E)) ≤ b*(1+‖x‖^(1+1/(k:ℝ))+‖z‖)) := by
  exact realize_fast ae be alex bl bm' bm hw hst hdir
    (alexandrov_zero_comparison_proved (volume : Measure E)) V hv hk hd

theorem realize_fast_density_proved
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (hst : BallAlexandrovStability (volume : Measure E))
    (hdir : AlexandrovDirichlet (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k)
    (hk : 0 < k) (hd : k < Module.finrank ℝ E) {D : ℝ} (hD : 0 < D) :
    ∃ v : EntirePotential (volume : Measure E),
      v.ν = ENNReal.ofReal D • singularRadialMeasure volume ∧
      TendstoLocallyUniformly (fun R : ℝ => fun x => v.f (R • x) / sphereMaximum v.f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop := by
  exact realize_fast_density ae be alex bl bm' bm hw hst hdir
    (alexandrov_zero_comparison_proved (volume : Measure E)) V hv hk hd hD
end P21481
