import P21481.ZeroComparisonProof
import P21481.Liouville
import P21481.GrowthThree
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)]

variable [MeasurableSpace E] [BorelSpace E]

theorem liouville_proved (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E:=E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ D > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e,
      ∀ u : EntirePotential μ, u.PinchedAt D ε →
      let d := Module.finrank ℝ E
      let b := D^((d:ℝ)⁻¹)
      let A := RadialEstimate u.f (b • W) (C*b*ε)
      let B := FastAlternative u.f ε
      (A ∨ B) ∧ (A → ¬ B) ∧ (ε = 0 → A →
        u.f = b • W ∧ TendstoLocallyUniformly
          (fun R : ℝ => fun x => u.f (R • x)/sphereMaximum u.f R)
          (fun x => ‖x‖^(1+1/(d:ℝ))) atTop) := by
  exact liouville μ dir (alexandrov_zero_comparison_proved μ) reg sch
    modulus spec ae be alex bl bm' bm hd

theorem growth_in_dimension_three_proved (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = 3)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ) :
    let growth := fun R : ℝ => Real.log (sphereMaximum u.f R) / Real.log R
    let profile := fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R
    (Tendsto growth atTop (𝓝 (4/3:ℝ)) ∧
      u.f = D^((3:ℝ)⁻¹) • modelRadial 3 (μ.real (ball (0:E) 1))) ∨
    (Tendsto growth atTop (𝓝 (3/2:ℝ)) ∧
      ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧
        TendstoLocallyUniformly profile
          (fun x => ‖V.orthogonalProjectionOnto x‖^(3/2:ℝ)) atTop ∧
        ∃ J : Set Vᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
          closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J) ∨
    (Tendsto growth atTop (𝓝 (2:ℝ)) ∧
      ∃ V : Submodule ℝ E, Module.finrank ℝ V = 1 ∧
        TendstoLocallyUniformly profile
          (fun x => ‖V.orthogonalProjectionOnto x‖^2) atTop) := by
  exact growth_in_dimension_three μ dir (alexandrov_zero_comparison_proved μ) reg sch
    modulus spec ae be alex bl bm' bm hd u hD hu
end P21481
