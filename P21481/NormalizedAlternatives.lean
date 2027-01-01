import P21481.GrowthOfAxisSplit
import P21481.NormalizedPreliminary
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)]

def FastAlternative (f : E → ℝ) (ε : ℝ) : Prop :=
    ∃ k : Fin (Module.finrank ℝ E), 0 < k.val ∧
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      (∀ L a, SectionFrames f L a →
        ∀ p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E),
        ∀ W : Submodule ℝ E,
        Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 W.starProjection) ↔
          W = V) ∧
      let q := 1+1/(k.val:ℝ)
      Tendsto (fun R => Real.log (sphereMaximum f R) / Real.log R) atTop (𝓝 q) ∧
      (2 ≤ k.val →
        (∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ R : ℝ in atTop,
          a*R^q ≤ sphereMaximum f R ∧ sphereMaximum f R ≤ b*R^q) ∧
        ∃ J : Set Vᗮ, IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
          closure (slopeImage univ f univ) = (V : Set E) + Vᗮ.subtype '' J) ∧
      (ε = 0 → TendstoLocallyUniformly
        (fun R : ℝ => fun x => f (R • x)/sphereMaximum f R)
        (fun x => ‖V.orthogonalProjectionOnto x‖^q) atTop)

def RadialEstimate (f W : E → ℝ) (η : ℝ) : Prop :=
  let d := Module.finrank ℝ E
  ∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ f x,
    |f x - W x| / ‖x‖^(1+(d:ℝ)⁻¹) + ‖p-gradient W x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ η

variable [MeasurableSpace E] [BorelSpace E]

theorem normalized_alternatives (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E:=E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched ε →
      RadialEstimate u.f W (C*ε) ∨ FastAlternative u.f ε := by
  intro W
  obtain ⟨ξ,hξ,_,e,he,C,hC,h⟩ := normalized_preliminary μ dir cmp reg sch modulus spec ae be bm hd
  obtain ⟨b,hb,hs⟩ := axis_splitting (μ:=μ) alex bl bm' bm hd hξ.1
  refine ⟨min e (min b (1/2)),lt_min he (lt_min hb (by norm_num)),C,hC,?_⟩
  intro ε hε u hu
  obtain ⟨he',hrest⟩ := le_min_iff.mp hε.2
  obtain ⟨hb',hh⟩ := le_min_iff.mp hrest
  rcases h ε ⟨hε.1,he'⟩ u hu with hr|⟨hv,_⟩
  · exact Or.inl hr
  have haxis := hs ε ⟨hε.1,hb'⟩ u hu hv
  obtain ⟨k,hk,V,hV,ht,hg,hj,hp⟩ := growth_of_axis_split alex bl bm' bm u (hu.mono hh) haxis
  exact Or.inr ⟨k,hk,V,hV,ht,hg,hj,fun h0 => hp (h0 ▸ hu)⟩

end P21481
