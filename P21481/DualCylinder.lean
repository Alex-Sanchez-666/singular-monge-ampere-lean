import P21481.CylinderFullProjection
import P21481.FullLongProjection
import P21481.SectionInteriorRank
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem dual_cylinder (hd : Module.finrank ℝ E = d)
    (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames u.f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d) (hk : 2 ≤ k.val)
    (hs : AxisSplitting u.f L p k) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = k.val ∧
      Tendsto (fun t => (longPlane (p t).w k.val).starProjection) atTop (𝓝 V.starProjection) ∧
      let J := closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)
      IsCompact J ∧ Convex ℝ J ∧ (interior J).Nonempty ∧
        J = Vᗮ.subtype ⁻¹' closure (dualEffective u.f) ∧
        closure (dualEffective u.f) = (V : Set E) + Vᗮ.subtype '' J ∧
        closure (slopeImage univ u.f univ) = (V : Set E) + Vᗮ.subtype '' J := by
  obtain ⟨V,hV,ht,_,hbound⟩ := short_plane μ hd u hu L a hf p k (by omega) hs
  obtain ⟨R,hR,hproj⟩ := hbound hk
  have hcomp (t : ℝ) (h : 0 < t) : IsCompact (sectionAt univ u.f t) :=
    sectionAt_isCompact one_pos h.le (subset_univ _)
      ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))
  have hp := (full_long_projection u.f u.nonneg hcomp L a hf p k hs V ht).2
  have hi : (interior (dualEffective u.f)).Nonempty :=
    (framed_interior u.f L a hf one_pos).mono (interior_mono (fun _ hy => ⟨1,one_pos,hy⟩))
  have hb : ∀ y ∈ dualEffective u.f, ‖y - V.starProjection y‖ ≤ R := by
    rintro y ⟨t,h,hmem⟩
    have hnorm : ‖Vᗮ.starProjection y‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hproj t h (mem_image_of_mem _ hmem))
    rwa [V.starProjection_orthogonal_val] at hnorm
  obtain ⟨hK,hc,hint,he,hj⟩ :=
    cylinder_of_full_projection V (dualEffective_convex u.f) hi hp hR hb
  refine ⟨V,hV,ht,hK,hc,hint,hj,he,?_⟩
  rw [← dualEffective_closure u.f u.convex u.zero u.nonneg L a hf]
  exact he

end P21481
