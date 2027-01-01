import P21481.PlaneExactDiameter
import P21481.PlaneEntireMomentLimit
import P21481.PlaneProfileTransfer
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_entire_exact_diameter (μ : Measure E) [μ.IsAddHaarMeasure]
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
        atTop (𝓝 (4*Real.sqrt (2*c))) := by
  obtain ⟨hs,h0,V,hV,⟨e,he⟩,⟨w,hw⟩,hm⟩ :=
    plane_entire_moment_limit μ interiorReg dir cmp reg sch modulus spec ae be alex bl bm' bm hd u hD hu hn
  obtain ⟨T,ht,b,hb,ha⟩ := hm e he w hw
  have ho : ⟪(e:E),(w:E)⟫ = 0 := (V.mem_orthogonal _).mp w.property _ e.property
  have hf := (plane_classical_of_mass μ interiorReg hd u hD hu hs h0
    (e := (e:E)) (w := (w:E)) he hw ho).1
  obtain ⟨c,hc,hl⟩ := plane_profile_transfer hV u.zero u.nonneg e he (w:E) ht hb ha
  exact ⟨(e:E),he,c,hc,hl,plane_exact_diameter u.convex hf u.nonneg he hc hl⟩
end
end P21481
