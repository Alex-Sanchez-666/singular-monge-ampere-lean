import P21481.BlockPowerComparison
import P21481.IsotropicOfCylinder
import P21481.CylinderConstant
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem fast_box_estimate (V : Submodule ℝ E) {k : ℕ}
    (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (u : EntirePotential (volume : Measure E)) (hu : u.ν = singularRadialMeasure volume)
    (he : ∀ x, u.f (-x) = u.f x) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
    IsCompact J → (interior J).Nonempty →
    TendstoLocallyUniformly (cylinderPotential V u.f k) (cylinderProfile V J k 1) atTop →
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ (x : V) (z : Vᗮ),
      a*(1+‖x‖^(1+1/(k:ℝ))+‖z‖) ≤ 1+u.f ((x:E)+(z:E)) ∧
      1+u.f ((x:E)+(z:E)) ≤ b*(1+‖x‖^(1+1/(k:ℝ))+‖z‖) := by
  intro J hj hi hl
  have hp : u.Pinched 0 := by
    intro S _
    simp [hu]
  obtain ⟨L,y,hf,_⟩ := section_frames_exist u (by norm_num) hp
  have h1 := framed_interior u.f L y hf one_pos
  have hc := cylinder_constant_pos V hv hk hj hi one_pos
  obtain ⟨hcont,ht⟩ := cylinder_profile_trace V k 1 hj (hi.mono interior_subset)
  have h := isotropic_of_cylinder V u.f (by omega : 0 < k) hcont hl
  simp_rw [ht] at h
  exact block_power_comparison V (by positivity) hc u.convex u.nonneg he h1 hj h

end P21481
