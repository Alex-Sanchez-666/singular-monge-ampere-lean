import P21481.SphereUpperOfPowerDiameter
import P21481.SphereLowerOfCylinder
import P21481.LogGrowthOfBounds
import P21481.SplitDiameterPowerUpper
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Growth in the higher-rank split branch, allowing a pinching error. -/
theorem pinched_split_growth (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 2 ≤ k.val)
    (hs : AxisSplitting u.f L p k) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
      let q := 1+1/(k.val:ℝ)
      IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J ∧
      (∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ R : ℝ in atTop,
        a*R^q ≤ sphereMaximum u.f R ∧ sphereMaximum u.f R ≤ b*R^q) ∧
      Tendsto (fun R => Real.log (sphereMaximum u.f R) / Real.log R) atTop (𝓝 q) := by
  obtain ⟨V,hv,ht,hj,hc,hi,_,_,he⟩ := dual_cylinder μ hd u hu L a hf p k hk hs
  obtain ⟨C,hC,hdiam⟩ := split_diameter_power_upper μ u hu L a hf p k hk hs
  have hk' : 0 < k.val := by omega
  obtain ⟨b,hb,hh⟩ := sphere_upper_of_power_diameter u.convex u.nonneg u.zero hk' hC hdiam
  obtain ⟨r,hr,hl⟩ := sphere_lower_of_cylinder u hu V hv hk' hj hC hdiam
  exact ⟨V,hv,ht,hj,hc,hi,he,⟨r,hr,b,hb,hl.and hh⟩,log_growth_of_bounds hr hb (hl.and hh)⟩

end P21481
