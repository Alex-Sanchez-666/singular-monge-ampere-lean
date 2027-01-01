import P21481.PlaneGreen
import P21481.PlaneLogBalance
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_entire_log_balance (μ : Measure E) [μ.IsAddHaarMeasure]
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
    StrictConvexOn ℝ univ u.f ∧ DifferentiableAt ℝ u.f 0 ∧
    ∃ V : Submodule ℝ E, PlaneGrowthData u.f V ∧
      (∃ e : V, ‖e‖ = 1) ∧ (∃ w : Vᗮ, ‖w‖ = 1) ∧
      ∀ e : V, ‖e‖ = 1 → ∀ w : Vᗮ, ‖w‖ = 1 →
      ∃ T, PlaneCoordinates (u.f ∘ planeChart (e:E) (w:E))
        (planeGradient u.f (e:E) (w:E) (e:E)) (planeGradient u.f (e:E) (w:E) (w:E)) T ∧
        ∃ C > (0:ℝ), ∀ᶠ P in atTop,
          let A := planeA (fun p => T p 0)
          |A P*Real.log (P/A P) - 2*(∫ s in Ioc 1 P, A s/s)| ≤ C*(1+A P) := by
  obtain ⟨hs,h0,V,hV,hE,hW,hgreen⟩ :=
    plane_green μ interiorReg dir cmp reg sch modulus spec ae be alex bl bm' bm hd u hD hu hn
  refine ⟨hs,h0,V,hV,hE,hW,?_⟩
  intro e he w hw
  have ho : ⟪(e:E),(w:E)⟫ = 0 := (V.mem_orthogonal _).mp w.property _ e.property
  have hf := (plane_classical_of_mass μ interiorReg hd u hD hu hs h0
    (e := (e:E)) (w := (w:E)) he hw ho).1
  have hvol : 0 < μ.real (ball (0:E) 1) := inv_pos.mp (ball_density_pos μ)
  exact plane_log_balance hV u.convex hf u.zero u.nonneg e he w hw
    (by positivity : 0 < D/(2*μ.real (ball (0:E) 1))) (hgreen e he w hw)
end
end P21481
