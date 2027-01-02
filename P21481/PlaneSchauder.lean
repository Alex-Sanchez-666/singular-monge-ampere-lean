import P21481.SchauderReduction
import P21481.PlaneDirichlet
import P21481.DirichletProof
import P21481.PlaneBL
import P21481.ScalarBLProof
import P21481.PlaneSpherical
import P21481.SphericalSeparationProof
import P21481.BrunnMinkowskiProof
import P21481.ExpansionProof
import P21481.PlaneReduced

section
open Module
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem plane_green_schauder (μ : Measure E) [μ.IsAddHaarMeasure]
    (interiorReg : StrictInteriorTwo μ)
    (reg : AlexandrovInteriorHalf μ)
    (modulus : InteriorSchauderModulus E)

    (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) :
    StrictConvexOn ℝ univ u.f ∧ DifferentiableAt ℝ u.f 0 ∧
    ∃ V : Submodule ℝ E, PlaneGrowthData u.f V ∧
      (∃ e : V, ‖e‖ = 1) ∧ (∃ w : Vᗮ, ‖w‖ = 1) ∧
      ∀ e : V, ‖e‖ = 1 → ∀ w : Vᗮ, ‖w‖ = 1 →
      ∀ P : ℝ, 1 < P →
      PlaneGreenIdentity (u.f ∘ planeChart (e:E) (w:E))
        (planeGradient u.f (e:E) (w:E) (e:E)) (planeGradient u.f (e:E) (w:E) (w:E))
        (D/(2*μ.real (ball (0:E) 1))) P := by
  exact plane_green μ interiorReg (alexandrov_dirichlet_proved μ) (alexandrov_zero_comparison_proved μ) reg (schauder_half_of_modulus modulus)
    modulus spherical_harmonic_separation_proved
    (fun _ => alexandrov_expansion_proved Measure.addHaar) (fun _ => scalar_brascamp_lieb_proved Measure.addHaar)
    (fun _ _ => alexandrov_expansion_proved Measure.addHaar) (fun _ _ => scalar_brascamp_lieb_proved Measure.addHaar)
    (fun _ _ => open_brunn_minkowski_proved Measure.addHaar)
    (fun _ => open_brunn_minkowski_proved Measure.addHaar) hd u hD hu hn

theorem plane_log_asymptotic_schauder (μ : Measure E) [μ.IsAddHaarMeasure]
    (interiorReg : StrictInteriorTwo μ)
    (reg : AlexandrovInteriorHalf μ)
    (modulus : InteriorSchauderModulus E)

    (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c > (0:ℝ), TendstoLocallyUniformly
      (fun R : ℝ => fun x => Real.log R/R^2*u.f (R • x))
      (fun x => c*⟪x,e⟫^2) atTop := by
  exact plane_log_asymptotic μ interiorReg (alexandrov_dirichlet_proved μ) (alexandrov_zero_comparison_proved μ) reg (schauder_half_of_modulus modulus)
    modulus spherical_harmonic_separation_proved
    (fun _ => alexandrov_expansion_proved Measure.addHaar) (fun _ => scalar_brascamp_lieb_proved Measure.addHaar)
    (fun _ _ => alexandrov_expansion_proved Measure.addHaar) (fun _ _ => scalar_brascamp_lieb_proved Measure.addHaar)
    (fun _ _ => open_brunn_minkowski_proved Measure.addHaar)
    (fun _ => open_brunn_minkowski_proved Measure.addHaar) hd u hD hu hn

theorem plane_transverse_corollary_schauder (μ : Measure E) [μ.IsAddHaarMeasure]
    (interiorReg : StrictInteriorTwo μ)
    (reg : AlexandrovInteriorHalf μ)
    (modulus : InteriorSchauderModulus E)

    (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    (hn : ∃ x y : E, ‖x‖ = ‖y‖ ∧ u.f x ≠ u.f y) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c > (0:ℝ), TendstoLocallyUniformly
      (fun R : ℝ => fun x => Real.log R/R^2*u.f (R • x))
      (fun x => c*⟪x,e⟫^2) atTop ∧
      Tendsto (fun t => diam (sectionAt univ u.f t)/Real.sqrt (t/Real.log t))
        atTop (𝓝 (4*Real.sqrt (2*c))) ∧
      let V := Submodule.span ℝ {e}
      (∀ κ : Measure Vᗮ, κ.IsAddHaarMeasure →
        ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ t in atTop,
          let S := κ.real (Vᗮ.subtype ⁻¹' sectionAt univ u.f t)
          m*(Real.log t)^2 ≤ S ∧ S ≤ M*(Real.log t)^2) ∧
      ¬ Bornology.IsBounded (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f) := by
  exact plane_transverse_corollary μ interiorReg (alexandrov_dirichlet_proved μ) (alexandrov_zero_comparison_proved μ) reg (schauder_half_of_modulus modulus)
    modulus spherical_harmonic_separation_proved
    (fun _ => alexandrov_expansion_proved Measure.addHaar) (fun _ => scalar_brascamp_lieb_proved Measure.addHaar)
    (fun _ _ => alexandrov_expansion_proved Measure.addHaar) (fun _ _ => scalar_brascamp_lieb_proved Measure.addHaar)
    (fun _ _ => open_brunn_minkowski_proved Measure.addHaar)
    (fun _ => open_brunn_minkowski_proved Measure.addHaar) hd u hD hu hn

end P21481
end
