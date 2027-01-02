import P21481.ExpansionProof
import P21481.GrowthReduced
import P21481.RigidityReduced

section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)]

variable [MeasurableSpace E] [BorelSpace E]

theorem liouville_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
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
    modulus spec
    (fun _ => alexandrov_expansion_proved Measure.addHaar) be
    (fun _ _ => alexandrov_expansion_proved Measure.addHaar) bl bm' bm hd

theorem growth_in_dimension_three_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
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
    modulus spec
    (fun _ => alexandrov_expansion_proved Measure.addHaar) be
    (fun _ _ => alexandrov_expansion_proved Measure.addHaar) bl bm' bm hd u hD hu

end P21481
end

section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem preliminary_rigidity_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    let γ := 1 - ((d:ℝ)+1)⁻¹
    ∃ ξ ∈ Ioo (0:ℝ) γ, κ < (γ-ξ)⁻¹ ∧
      ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ D > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e,
      ∀ u : EntirePotential μ, u.PinchedAt D ε →
        let b := D^((d:ℝ)⁻¹)
        (∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ u.f x,
          |u.f x - (b • W) x| / ‖x‖^κ + ‖p-gradient (b • W) x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*b*ε) ∨
        (∃ B > (0:ℝ), ∀ᶠ s in atTop, μ.real (sectionAt univ u.f s) ≤ B*s^(γ-ξ)) ∧
        ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^((γ-ξ)⁻¹) < u.f x := by
  exact preliminary_rigidity μ dir (alexandrov_zero_comparison_proved μ) reg sch
    modulus spec
    (fun _ => alexandrov_expansion_proved Measure.addHaar) bl bm hd

theorem exact_critical_rigidity_expanded (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    ∀ D > (0:ℝ), ∀ u : EntirePotential μ,
      u.ν = ENNReal.ofReal D • singularRadialMeasure μ →
      (∃ M : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x ∈ sphere (0:E) R, u.f x ≤ M*R^κ) →
      u.f = D^((d:ℝ)⁻¹) • W := by
  exact exact_critical_rigidity μ dir (alexandrov_zero_comparison_proved μ) reg sch
    modulus spec
    (fun _ => alexandrov_expansion_proved Measure.addHaar) bl bm hd

end P21481
end
