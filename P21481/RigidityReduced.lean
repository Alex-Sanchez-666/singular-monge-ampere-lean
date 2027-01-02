import P21481.ZeroComparisonProof
import P21481.ReplacementSupremum
import P21481.PreliminaryRigidity
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem replacement_supremum_proved (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ m > (0:ℝ), ∃ B > (0:ℝ), ∃ M > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ (U : E → ℝ) (g : E) (k ε : ℝ), ConvexOn ℝ (ball x r) U →
    0 ≤ ε →
    let errors := (fun y => |removePlane U g k y - W y|) '' ball x r
    let η := sSup errors
    BddAbove errors → η/r^2 + ε ≤ δ →
    (∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) U D) ∧
      μ (slopeImage (ball x r) U D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D)) →
    ∃ V : E → ℝ,
      let D := ball x (c*r)
      let H := fderiv ℝ (gradient (fun w => V (x + r • w) / r^2))
      D ⊆ ball x r ∧ ConvexOn ℝ D V ∧
      (∀ y ∈ D, ContDiffAt ℝ 2 V y ∧
        (fderiv ℝ (gradient V) y).det = (fderiv ℝ (gradient W) y).det) ∧
      sSup ((fun y => |removePlane U g k y - V y|) '' D) ≤ C*ε*r^2 ∧
      sSup ((fun y => |(V-W) y|) '' D) + r*sSup ((fun y => ‖gradient (V-W) y‖) '' D) +
        r^2*sSup ((fun y => ‖fderiv ℝ (gradient (V-W)) y‖) '' D) ≤ C*(η+ε*r^2) ∧
      ∀ y ∈ ball (0:E) c, (∀ v, m*‖v‖^2 ≤ ⟪H y v,v⟫ ∧ ⟪H y v,v⟫ ≤ B*‖v‖^2) ∧
        ∀ z ∈ ball (0:E) c, ‖H y - H z‖ ≤ M*Real.sqrt ‖y-z‖ := by
  exact replacement_supremum μ dir (alexandrov_zero_comparison_proved μ) reg sch hd

theorem preliminary_rigidity_proved (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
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
    modulus spec alex bl bm hd

theorem exact_critical_rigidity_proved (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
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
    modulus spec alex bl bm hd
end P21481
