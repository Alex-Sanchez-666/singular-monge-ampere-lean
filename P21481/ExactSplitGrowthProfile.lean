import P21481.CylinderCorollary
import P21481.GrowthProfileOfCylinder
import P21481.CylinderOfLiouville
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Exact branch with at least two long axes. This proof starts from the
section splitting and does not use the Liouville profile as input. -/
theorem exact_split_growth_profile
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : Module.finrank ℝ E = d)
    (hw : AlexandrovWeakContinuity (volume : Measure E))
    (u : EntirePotential (volume : Measure E)) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure volume)
    (k : Fin d) (hk : 2 ≤ k.val) :
    let f := (D^(1/(d:ℝ)))⁻¹ • u.f
    ∀ (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E), SectionFrames f L a →
    ∀ p : ∀ t, PrincipalFrame (L t) d, AxisSplitting f L p k →
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
      let q := 1+1/(k.val:ℝ)
      let c := cylinderConstant V J k.val D
      IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J ∧
      (∀ (W : Submodule ℝ E) (K : Set Wᗮ), IsCompact K → K.Nonempty →
        closure (slopeImage univ u.f univ) = (W : Set E) + Wᗮ.subtype '' K → V = W) ∧
      0 < c ∧ Tendsto (fun R : ℝ => sphereMaximum u.f R / R^q) atTop (𝓝 c) ∧
      (∀ᶠ R : ℝ in atTop, (c/2)*R^q ≤ sphereMaximum u.f R ∧ sphereMaximum u.f R ≤ (2*c)*R^q) ∧
      Tendsto (fun R => Real.log (sphereMaximum u.f R) / Real.log R) atTop (𝓝 q) ∧
      TendstoLocallyUniformly (fun R : ℝ => fun x => u.f (R • x) / sphereMaximum u.f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^q) atTop := by
  intro f L a hf p hs
  obtain ⟨V,hv,hlim,hj,hc,hi,he,hl⟩ :=
    cylinder_corollary alex bl bm' bm hd hw u hD hu k hk L a hf p hs
  rw [exact_dual_closure u hD hu] at he
  refine ⟨V,hv,hlim,hj,hc,hi,he,?_,growth_profile_of_cylinder V hv hk hj hi hD
    (continuousOn_univ.mp (u.convex.continuousOn isOpen_univ)) hl⟩
  intro W K hK hn hW
  exact cylinder_plane_unique V W hj (hi.mono interior_subset) hK hn (he.symm.trans hW)

end P21481
