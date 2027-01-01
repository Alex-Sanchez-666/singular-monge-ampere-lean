import P21481.CylinderLimitMass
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

theorem cylinder_exact_split (hw : AlexandrovWeakContinuity μ)
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (u : EntirePotential μ) {d : ℝ} (hd : 0 < d)
    (hu : u.ν = ENNReal.ofReal d • singularRadialMeasure μ)
    (hj : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)))
    {t : ℕ → ℝ} (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop atTop)
    {H : E → ℝ}
    (h : TendstoLocallyUniformly (fun i => cylinderPotential V u.f k (t i)) H atTop)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x ∈ V, H x = c * ‖x‖ ^ (1+1/(k:ℝ))) :
    ∀ (x : V) (z : Vᗮ), H ((x:E)+(z:E)) =
      c * ‖x‖ ^ (1+1/(k:ℝ)) +
        baseSupport (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)) z := by
  have hm := cylinder_limit_mass μ hw V hv hk u hu hp ht h
  refine cylinder_limit_split μ V k (by omega) u.convex u.nonneg u.zero hj ht
    (cylinder_pointwise V u.f k h) hc hl ?_ ?_
  · rw [← hm _ MeasurableSet.univ,projected_open_mass μ _ hd isOpen_univ]
    exact ⟨_,mem_univ _,0,rfl⟩
  have ho : IsOpen (V : Set E)ᶜ := V.closed_of_finiteDimensional.isOpen_compl
  rw [← hm _ ho.measurableSet]
  apply nonpos_iff_eq_zero.mp
  by_contra! hn
  obtain ⟨_,hx,y,rfl⟩ := (projected_open_mass μ V.starProjection hd ho).mp hn
  exact hx (V.starProjection_apply_mem y)

end P21481
