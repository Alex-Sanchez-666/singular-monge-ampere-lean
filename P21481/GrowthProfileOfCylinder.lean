import P21481.IsotropicOfCylinder
import P21481.CylinderConstant
import P21481.GrowthOfPowerLimit
import P21481.NormalizeSphereProfile
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem growth_profile_of_cylinder (V : Submodule ℝ E) {k : ℕ}
    (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    {J : Set Vᗮ} (hj : IsCompact J) (hi : (interior J).Nonempty)
    {D : ℝ} (hd : 0 < D) {f : E → ℝ} (hf : Continuous f)
    (hl : TendstoLocallyUniformly (cylinderPotential V f k)
      (cylinderProfile V J k D) atTop) :
    let p := 1+1/(k:ℝ)
    let c := cylinderConstant V J k D
    0 < c ∧ Tendsto (fun R : ℝ => sphereMaximum f R / R^p) atTop (𝓝 c) ∧
    (∀ᶠ R : ℝ in atTop, (c/2)*R^p ≤ sphereMaximum f R ∧ sphereMaximum f R ≤ (2*c)*R^p) ∧
    Tendsto (fun R => Real.log (sphereMaximum f R) / Real.log R) atTop (𝓝 p) ∧
    TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x) / sphereMaximum f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^p) atTop := by
  have hc := cylinder_constant_pos V hv hk hj hi hd
  obtain ⟨hcont,he⟩ := cylinder_profile_trace V k D hj (hi.mono interior_subset)
  have h := isotropic_of_cylinder V f (by omega : 0 < k) hcont hl
  simp_rw [he] at h
  obtain ⟨ht,hp⟩ := normalize_sphere_profile V (by omega) (by positivity) hc hf h
  obtain ⟨hb,hlog⟩ := growth_of_power_limit hc ht
  exact ⟨hc,ht,hb,hlog,hp⟩

end P21481
