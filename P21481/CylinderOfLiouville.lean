import P21481.ExactDualClosure
import P21481.CylinderPlaneUnique
import P21481.ProfileLongSubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The two-scale corollary using the growth, slope image and normalized
profile of the Liouville branch, with its given plane and dimension. -/
theorem cylinder_of_liouville (hw : AlexandrovWeakContinuity (volume : Measure E))
    (u : EntirePotential (volume : Measure E)) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure volume)
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 2 ≤ k)
    (hg : ∃ a > (0:ℝ), ∃ b : ℝ, ∀ᶠ R : ℝ in atTop,
      a * R^(1+1/(k:ℝ)) ≤ sphereMaximum u.f R ∧
      sphereMaximum u.f R ≤ b * R^(1+1/(k:ℝ)))
    (hp : TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop)
    (hs : ∃ J : Set Vᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J) :
    let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
    IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (dualEffective u.f) = (V : Set E) + Vᗮ.subtype '' J ∧
      TendstoLocallyUniformly (cylinderPotential V u.f k) (cylinderProfile V J k D) atTop := by
  obtain ⟨J,hj,hc,hi,he⟩ := hs
  obtain ⟨a,ha,b,hb⟩ := hg
  rw [← exact_dual_closure u hD hu] at he
  have heq := cylinder_base_closure V hj he
  have hlim := cylinder_limit_of_long_profiles hw V hv hk u hD hu
    (profile_to_long_subsequence V u.f (by omega : 0 < k) ha hb hp)
  dsimp only at hlim ⊢
  rw [heq] at hlim ⊢
  exact ⟨hj,hc,hi,he,hlim hj hc hi⟩

end P21481
