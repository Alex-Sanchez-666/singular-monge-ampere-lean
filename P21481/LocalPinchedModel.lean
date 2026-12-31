import P21481.EntirePotential
import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem local_pinched_model (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) {u : EntirePotential μ} {ε : ℝ} (hu : u.Pinched ε)
    {x : E} {r : ℝ} (hz : (0:E) ∉ ball x r) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∀ D ⊆ ball x r, MeasurableSet D →
      ENNReal.ofReal (1-ε) * μ (slopeImage (ball x r) W D) ≤ μ (slopeImage (ball x r) u.f D) ∧
      μ (slopeImage (ball x r) u.f D) ≤ ENNReal.ofReal (1+ε) * μ (slopeImage (ball x r) W D) := by
  intro W D hD hm
  have he : μ (slopeImage (ball x r) W D) = singularRadialMeasure μ D :=
    model_radial_mass μ (by omega) rfl isOpen_ball hD hm (fun h => hz (hD h))
  rw [he,slopeImage_restrict u.convex (subset_univ _) (by rwa [isOpen_ball.interior_eq]),← u.mass D hm]
  exact hu D hm

end P21481
