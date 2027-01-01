import P21481.PlaneLineProjection
import P21481.PlaneInverseLimit
import P21481.PlaneMomentPositiveModel
import P21481.PlaneLocalTransfer
import P21481.PlaneScaledMomentLimit
import P21481.PlaneScalarTransfer
import P21481.PlaneAxisRays
open Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_profile_transfer {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z) (e : V) (he : ‖e‖ = 1) (w : E)
    {T : ℝ → ℝ → ℝ} {X Y : ℝ × ℝ → ℝ}
    (ht : PlaneCoordinates (f ∘ planeChart (e:E) w) X Y T)
    {b : ℝ} (hb : 0 < b)
    (ha : Tendsto (fun P => planeA (fun p => T p 0) P/Real.log P) atTop (𝓝 (2*b))) :
    ∃ c > (0:ℝ), TendstoLocallyUniformly
      (fun R : ℝ => fun x => Real.log R/R^2*f (R • x))
      (fun x => c*⟪x,(e:E)⟫^2) atTop := by
  have h1 := plane_axis_dilate h e he 1
  simp only [one_mul,one_pow] at h1
  have hm := plane_maximum_positive (fun R : ℝ => hn (R • (e:E))) h1
  have hs (x y : ℝ) : f (x • (e:E)) + X (x,0)*(y-x) ≤ f (y • (e:E)) := by
    simpa [planeChart] using ht.support x 0 y 0
  have hl := plane_inverse_limit (q := fun p => T p 0) hs hm (plane_axis_dilate h e he) (fun p => ht.inverse p 0)
  obtain ⟨hp,hr⟩ := plane_axis_rays h hz hn e he w ht
  have hq : Continuous (fun p => T p 0) :=
    ht.continuous.comp (continuous_id'.prodMk continuous_const)
  have hd := plane_scaled_moment_limit hq hp hr (plane_natural_scale hm h.2.1).1 hl
  have hu := plane_scalar_transfer hb hm h.2.1 ha hd
  refine ⟨_,div_pos plane_moment_positive_model (by positivity : 0 < 2*b),?_⟩
  exact plane_local_transfer hm hu (h.2.2.1.congr_right (plane_line_projection h.1 e he))
end P21481
