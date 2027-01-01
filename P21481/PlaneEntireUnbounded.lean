import P21481.PlaneEntireExactDiameter
import P21481.PlaneUnboundedProjection
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_entire_unbounded (μ : Measure E) [μ.IsAddHaarMeasure]
    (interiorReg : StrictInteriorTwo μ)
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
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c > (0:ℝ), TendstoLocallyUniformly
      (fun R : ℝ => fun x => Real.log R/R^2*u.f (R • x))
      (fun x => c*⟪x,e⟫^2) atTop ∧
      Tendsto (fun t => diam (sectionAt univ u.f t)/Real.sqrt (t/Real.log t))
        atTop (𝓝 (4*Real.sqrt (2*c))) ∧
      ∀ V : Submodule ℝ E, Module.finrank ℝ V = 1 →
        ¬ Bornology.IsBounded (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f) := by
  obtain ⟨e,he,c,hc,hp,hl⟩ :=
    plane_entire_exact_diameter μ interiorReg dir cmp reg sch modulus spec ae be alex bl bm' bm hd u hD hu hn
  exact ⟨e,he,c,hc,hp,hl,plane_unbounded_projection u hD hu (by positivity) hl⟩
end
end P21481
