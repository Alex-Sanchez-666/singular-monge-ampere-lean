import P21481.ShortSliceDoubling
import P21481.CoreOfRankBound
import P21481.TailSmall
import P21481.TubeSupport
import P21481.RankDilation
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem split_short_sections (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 0 < k.val)
    (hs : AxisSplitting u.f L p k) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      ∀ (κ : Measure Vᗮ), κ.IsAddHaarMeasure →
        let S := fun t => κ.real (Vᗮ.subtype ⁻¹' sectionAt univ u.f t)
        let Q := fun t => volumeFactor (L t) / (diam (sectionAt univ u.f t))^k.val
        (∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, A*Q t ≤ S t ∧ S t ≤ B*Q t) ∧
        Tendsto (fun t : ℝ => S (2*t) / S t) atTop (𝓝 1) := by
  obtain ⟨c,hc,D,_,ν,hν,he,V,hV,ht⟩ := hs
  refine ⟨V,hV,ht,?_⟩
  intro κ hκ S Q
  have hcomp (t : ℝ) (h : 0 < t) : IsCompact (sectionAt univ u.f t) :=
    sectionAt_isCompact one_pos h.le (subset_univ _)
      ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have hp := he.mono fun _ h => h.2.2
  constructor
  · have h := short_slice_volume μ u.f u.nonneg hcomp (u.section_diameter_positive le_rfl hu)
      L a hf V κ (fun t => longPlane (p t).w k.val) hc ht hp
    rw [hV] at h
    exact h
  have hz : Tendsto (fun t : ℝ => D*t^(-ν)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hν).const_mul D
  apply short_slice_doubling μ hd u hu L a hf p k hk V κ hc ht hp (he.mono fun _ h => h.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun t => (div_pos ((p t).pos k) ((p t).pos 0)).le)
    (he.mono fun _ h => h.2.1)

end P21481
