import P21481.AlexandrovWeakContinuity
import P21481.CylinderPotential
import P21481.CylinderMeasureLimit
import P21481.CylinderScaleMass
import P21481.CylinderTestLimit
import P21481.ProjectedOpenMass
import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_pointwise (V : Submodule ℝ E) (f : E → ℝ) (k : ℕ)
    {t : ℕ → ℝ} {H : E → ℝ}
    (h : TendstoLocallyUniformly (fun i => cylinderPotential V f k (t i)) H atTop) :
    ∀ (x : V) (z : Vᗮ), Tendsto (fun n => cylinderScale V f k (t n) x z)
      atTop (𝓝 (H ((x:E)+(z:E)))) := by
  intro x z
  simpa only [cylinderPotential_pair] using
    h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ((x:E)+(z:E)))

theorem cylinder_limit_mass (hw : AlexandrovWeakContinuity μ)
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (u : EntirePotential μ) {d : ℝ} (hu : u.ν = ENNReal.ofReal d • singularRadialMeasure μ)
    {t : ℕ → ℝ} (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop atTop)
    {H : E → ℝ}
    (h : TendstoLocallyUniformly (fun i => cylinderPotential V u.f k (t i)) H atTop) :
    ∀ A, MeasurableSet A →
      (ENNReal.ofReal d • (singularRadialMeasure μ).map V.starProjection) A =
        μ (slopeImage univ H A) := by
  let := cylinder_measure_finite μ V (by omega) d
  refine identify_alexandrov_limit μ hw _ H _ (fun i =>
    cylinderPotential_convex V k u.convex (hp i))
    (cylinder_limit_convex V k u.convex ht (cylinder_pointwise V u.f k h)) h ?_
    _ (cylinder_measure_limit μ V hv hk d ht)
  intro i A hA
  exact (cylinder_scale_mass μ V hv u hu (hp i) hA).symm

end P21481
