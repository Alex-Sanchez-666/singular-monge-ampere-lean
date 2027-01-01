import P21481.SplitDiameterPowerUpper
import P21481.PowerDiameterBound
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

variable [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem split_cylinder_compactness (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 2 ≤ k.val)
    (hs : AxisSplitting u.f L p k) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
      IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
      ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → Tendsto t atTop atTop →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : E → ℝ,
          TendstoLocallyUniformly (fun i => cylinderPotential V u.f k.val (t (φ i))) H atTop := by
  obtain ⟨V,hv,hlim,hj,hconv,hi,_⟩ := dual_cylinder μ hd u hu L a hf p k hk hs
  obtain ⟨_,_,hdiam⟩ := split_diameter_power_upper μ u hu L a hf p k hk hs
  refine ⟨V,hv,hlim,hj,hconv,hi,?_⟩
  intro t ht htop
  exact cylinder_subsequence V k.val u.convex u.nonneg hj ht
    (fun x _ => power_diameter_bdd u.convex u.nonneg u.zero (k:=k.val) (by omega) hdiam ht htop x)

end P21481
