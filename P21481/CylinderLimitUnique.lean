import P21481.CylinderCoefficient
import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

noncomputable def cylinderProfile (V : Submodule ℝ E) (J : Set Vᗮ) (k : ℕ) (d : ℝ)
    (y : E) : ℝ :=
  (d*(angularMoment volume V.starProjection.toLinearMap).toReal /
    (volume.real (ball (0:V) 1) * volume.real J))^((k:ℝ)⁻¹) / (1+1/(k:ℝ)) *
    ‖V.orthogonalProjectionOnto y‖ ^ (1+1/(k:ℝ)) +
    baseSupport J (Vᗮ.orthogonalProjectionOnto y)

theorem cylinder_limit_unique (hw : AlexandrovWeakContinuity (volume : Measure E))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (u : EntirePotential (volume : Measure E)) {d : ℝ} (hd : 0 < d)
    (hu : u.ν = ENNReal.ofReal d • singularRadialMeasure volume)
    {t : ℕ → ℝ} (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop atTop)
    {H : E → ℝ}
    (h : TendstoLocallyUniformly (fun i => cylinderPotential V u.f k (t i)) H atTop)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x ∈ V, H x = c * ‖x‖ ^ (1+1/(k:ℝ))) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
    IsCompact J → Convex ℝ J → (interior J).Nonempty → H = cylinderProfile V J k d := by
  intro J hj hconv hi
  have hs := cylinder_exact_split volume hw V hv hk u hd hu hj hp ht h hc hl
  have hm := cylinder_limit_mass volume hw V hv hk u hu hp ht h
  have he := cylinder_coefficient V hv (by omega) hj hconv hi hc hd hs hm
  funext y
  have hsum : V.starProjection y + Vᗮ.starProjection y = y := by
    rw [V.starProjection_orthogonal_val,add_comm,sub_add_cancel]
  have hy := hs (V.orthogonalProjectionOnto y) (Vᗮ.orthogonalProjectionOnto y)
  change H (V.starProjection y + Vᗮ.starProjection y) = _ at hy
  rw [hsum,he] at hy
  exact hy

end P21481
