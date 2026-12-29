import P21481.Restriction

/-!
DRAFT • awaiting Lean verification.
The comparison step in sections/compression.tex, before the volume change.
The same domain need not be used for both potentials.
-/

namespace P21481
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If W lies strictly above V in G, but not on its boundary, each
supporting slope of W attained in G also supports V somewhere in G.
Only the lower function V needs convexity. -/
theorem comparison_slope_image
    {D F G : Set E} {V W : E → ℝ}
    (hG : IsOpen G) (hK : IsCompact (closure G))
    (hD : closure G ⊆ D) (hF : closure G ⊆ F)
    (hc : ConvexOn ℝ D V) (hv : ContinuousOn V (closure G))
    (hi : ∀ x ∈ G, V x < W x)
    (hb : ∀ x ∈ frontier G, W x ≤ V x) :
    slopeImage F W G ⊆ slopeImage D V G := by
  rintro p ⟨x,hx,hp⟩
  have hxK : x ∈ closure G := subset_closure hx
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨x,hxK⟩
    (hv.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun a => V a - ⟪p,a⟫) (closure G))
  have hzG : z ∈ G := by
    by_contra hzout
    have hf : z ∈ frontier G := ⟨hz,fun h => hzout (interior_subset h)⟩
    have hs := hp z (hF hz)
    rw [inner_sub_right] at hs
    have hm : V z - ⟪p,z⟫ ≤ V x - ⟪p,x⟫ := hmin hxK
    linarith [hi x hx,hb z hf]
  refine ⟨z,hzG,?_⟩
  have hzint : z ∈ interior (closure G) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hG.mem_nhds hzG) subset_closure)
  rw [← slopes_restrict hc hD hzint]
  intro a ha
  have hm : V z - ⟪p,z⟫ ≤ V a - ⟪p,a⟫ := hmin ha
  rw [inner_sub_right]
  linarith

/-- Pull back a supporting slope through a linear map T, with adjoint A,
then add the slope b of an affine perturbation. -/
theorem affine_pullback_slopes
    (T A : E →ₗ[ℝ] E) (hadj : ∀ p x, ⟪A p,x⟫ = ⟪p,T x⟫)
    (b : E) (c : ℝ) (D G : Set E) (V : E → ℝ) :
    (fun p => A p + b) '' slopeImage D V (T '' G) ⊆
      slopeImage (T ⁻¹' D) (fun x => V (T x) + ⟪b,x⟫ + c) G := by
  rintro _ ⟨p,⟨_,⟨x,hx,rfl⟩,hp⟩,rfl⟩
  refine ⟨x,hx,?_⟩
  intro z hz
  have hs := hp (T z) hz
  rw [inner_add_left, hadj, map_sub]
  simp only [inner_sub_right] at hs ⊢
  linarith

/-- The inclusion whose Haar volume gives the determinant comparison.
The two domain conditions concern the entire closed comparison region. -/
theorem shear_comparison
    (T A : E →ₗ[ℝ] E) (hadj : ∀ p x, ⟪A p,x⟫ = ⟪p,T x⟫)
    (b : E) (c : ℝ) {D G : Set E} {V : E → ℝ}
    (hG : IsOpen G) (hK : IsCompact (closure G))
    (hD : closure G ⊆ D) (hT : MapsTo T (closure G) D)
    (hc : ConvexOn ℝ D V) (hv : ContinuousOn V (closure G))
    (hi : ∀ x ∈ G, V x < V (T x) + ⟪b,x⟫ + c)
    (hb : ∀ x ∈ frontier G, V (T x) + ⟪b,x⟫ + c ≤ V x) :
    (fun p => A p + b) '' slopeImage D V (T '' G) ⊆ slopeImage D V G :=
  (affine_pullback_slopes T A hadj b c D G V).trans
    (comparison_slope_image hG hK hD (show closure G ⊆ T ⁻¹' D from hT) hc hv hi hb)

theorem shear_volume_comparison [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E →ₗ[ℝ] E) (b : E) (S R : Set E)
    (hincl : (fun p => A p + b) '' S ⊆ R) :
    μ (A '' S) ≤ μ R := by
  rw [← measure_preimage_add_right μ b R]
  apply measure_mono
  rintro _ ⟨p,hp,rfl⟩
  exact hincl ⟨p,hp,rfl⟩

end P21481
