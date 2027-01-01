import P21481.ProfileLongSubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

/-- Dependence only on the two radii, and the order of the axial values. -/
structure OrderedBlocks (V : Submodule ℝ E) (f : E → ℝ) : Prop where
  radial : ∀ x ∈ V, ∀ z ∈ Vᗮ, ∀ y ∈ V, ∀ w ∈ Vᗮ,
    ‖x‖ = ‖y‖ → ‖z‖ = ‖w‖ → f (x+z) = f (y+w)
  order : ∀ x ∈ V, ∀ z ∈ Vᗮ, ‖x‖ = ‖z‖ → f z ≤ f x

theorem OrderedBlocks.even {V : Submodule ℝ E} {f : E → ℝ}
    (h : OrderedBlocks V f) (y : E) : f (-y) = f y := by
  have hx := V.starProjection_apply_mem y
  have hz := Vᗮ.starProjection_apply_mem y
  have hh := h.radial _ (V.neg_mem hx) _ (Vᗮ.neg_mem hz) _ hx _ hz (norm_neg _) (norm_neg _)
  rw [← neg_add,Submodule.starProjection_add_starProjection_orthogonal] at hh
  exact hh

omit [FiniteDimensional ℝ E] in
theorem OrderedBlocks.limit {V : Submodule ℝ E} {f H : E → ℝ}
    (h : OrderedBlocks V f) (hn : ∀ x, 0 ≤ f x)
    (hl : ∀ x, Tendsto (fun R : ℝ => f (R • x)/sphereMaximum f R) atTop (𝓝 (H x))) :
    OrderedBlocks V H := by
  constructor
  · intro x hx z hz y hy w hw he he'
    apply tendsto_nhds_unique (hl (x+z))
    refine (hl (y+w)).congr (fun R => ?_)
    rw [smul_add,smul_add,h.radial _ (V.smul_mem R hy) _ (Vᗮ.smul_mem R hw)
      _ (V.smul_mem R hx) _ (Vᗮ.smul_mem R hz) (by simp [norm_smul,he])
      (by simp [norm_smul,he'])]
  intro x hx z hz he
  apply le_of_tendsto_of_tendsto (hl z) (hl x)
  refine Eventually.of_forall fun R => ?_
  have hnon : 0 ≤ sphereMaximum f R := by
    exact Real.sSup_nonneg (by rintro _ ⟨a,_,rfl⟩; exact hn a)
  exact div_le_div_of_nonneg_right (h.order _ (V.smul_mem R hx) _ (Vᗮ.smul_mem R hz)
    (by simp [norm_smul,he])) hnon

end P21481
