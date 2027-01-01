import P21481.RankOneGrowth
import P21481.SplitPlaneAllFrames
import P21481.PinchedSplitGrowth
import P21481.ExactSplitSphereProfile
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The growth alternative for normalized solutions once splitting is known. -/
theorem growth_of_axis_split
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (u : EntirePotential μ) (hu : u.Pinched (1/2)) (hs : HasAxisSplit u.f) :
    ∃ k : Fin (Module.finrank ℝ E), 0 < k.val ∧
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      (∀ L a, SectionFrames u.f L a →
        ∀ p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E),
        ∀ W : Submodule ℝ E,
        Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 W.starProjection) ↔
          W = V) ∧
      let q := 1+1/(k.val:ℝ)
      Tendsto (fun R => Real.log (sphereMaximum u.f R) / Real.log R) atTop (𝓝 q) ∧
      (2 ≤ k.val →
        (∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ R : ℝ in atTop,
          a*R^q ≤ sphereMaximum u.f R ∧ sphereMaximum u.f R ≤ b*R^q) ∧
        ∃ J : Set Vᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
          closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J) ∧
      (u.Pinched 0 → TendstoLocallyUniformly
        (fun R : ℝ => fun x => u.f (R • x)/sphereMaximum u.f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^q) atTop) := by
  obtain ⟨k,hk,⟨L,a,hf,hp⟩,hsplit⟩ := hs
  let p := fun t => Classical.choice (hp t)
  have h := hsplit L a hf p
  have hcopy := h
  obtain ⟨_,_,_,_,_,_,_,V,hv,ht⟩ := hcopy
  have uniq (M b) (hg : SectionFrames u.f M b)
      (r : ∀ t, PrincipalFrame (M t) (Module.finrank ℝ E)) (W : Submodule ℝ E) :
      Tendsto (fun t => (longPlane (r t).w k.val).starProjection) atTop (𝓝 W.starProjection) ↔
        W = V := by
    have hlim := split_plane_all_frames u.convex u.nonneg L a hf p k h V ht M b hg r
    constructor
    · intro hw
      have he := tendsto_nhds_unique hw hlim
      ext x
      rw [← W.starProjection_eq_self_iff,← V.starProjection_eq_self_iff,he]
    rintro rfl
    exact hlim
  refine ⟨k,hk,V,hv,uniq,?_,?_,fun hz =>
    exact_split_sphere_profile alex bl bm' bm u hz L a hf p k hk h V hv ht⟩
  · by_cases h2 : 2 ≤ k.val
    · obtain ⟨_,_,_,_,_,_,_,_,hl⟩ := pinched_split_growth rfl u hu L a hf p k h2 h
      exact hl
    have h1 : k.val = 1 := by omega
    simpa [h1,show (1:ℝ)+1=2 by norm_num] using
      (show Tendsto (fun R => Real.log (sphereMaximum u.f R) / Real.log R) atTop (𝓝 2) from
        rank_one_growth rfl u hu L a hf p k h1 h)
  intro h2
  obtain ⟨W,_,hw,hj,hc,hi,he,hb,_⟩ := pinched_split_growth rfl u hu L a hf p k h2 h
  have heq := (uniq L a hf p W).mp hw
  subst W
  exact ⟨hb,_,hj,hc,hi,he⟩

end P21481
