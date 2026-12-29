import P21481.TangentPointLimit
import P21481.TangentLimitGeometry
import P21481.TangentLimitMass
import P21481.ZeroRayDimension
import P21481.LongAxes
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The contact set after subtracting the tangent plane has dimension
strictly below (d-1)/2, including in the borderline odd dimensions. -/
theorem contact_dimension (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Module.finrank ℝ E) (ho : IsOpen D) (h0 : (0:E) ∈ D)
    (hc : ConvexOn ℝ D u) (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z)
    (hma : ComparableMA μ D u) :
    2 * Module.finrank ℝ (Submodule.span ℝ {z ∈ D | u z = 0}) < Module.finrank ℝ E - 1 := by
  let d := Module.finrank ℝ E
  have hd0 : 0 < d := Module.finrank_pos
  let : NeZero (Module.finrank ℝ E) := ⟨hd0.ne'⟩
  obtain ⟨m,L,_,_,hL,_,_,_,hlocal,_⟩ := local_regularity μ hd rfl D u ho h0 hc hma
  have hzero : (0:E) ∈ slopes D u 0 := by
    intro z hz
    simpa [hu] using hn z hz
  have hm : m = 0 := by
    have h := hlocal.self_of_nhds.2.2 0 hzero
    have hp : (1:ℝ)/(Module.finrank ℝ E:ℝ) ≠ 0 := by positivity
    rw [norm_zero,Real.zero_rpow hp,mul_zero,zero_sub,norm_neg] at h
    exact norm_le_zero_iff.mp h
  have hs : ∀ᶠ x in 𝓝 (0:E), ∀ p ∈ slopes D u x, ‖p‖ ≤ L*‖x‖^(1/(d:ℝ)) := by
    filter_upwards [hlocal] with x hx
    intro p hp
    simpa only [hm,sub_zero] using hx.2.2 p hp
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hF : (F : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨U,ht⟩ := tangent_point_limit hd0 ho h0 hc hu hn hL hs hF
  obtain ⟨hcv,hU,hz⟩ := tangent_limit_geometry hd0 ho h0 hc hu hn hF ht
  obtain ⟨c,hc0,hl⟩ := tangent_limit_mass μ hd0 ho h0 hc hL hs hma hF ht
  have hS : Convex ℝ {z ∈ D | u z = 0} := by
    intro x hx y hy a b ha hb hab
    have h := hc.1 hx.1 hy.1 ha hb hab
    refine ⟨h,le_antisymm ?_ (hn _ h)⟩
    simpa only [hx.2,hy.2,smul_zero,add_zero] using hc.2 hx.1 hy.1 ha hb hab
  exact dimension_of_zero_rays μ hd hcv hU hS ⟨h0,hu⟩ (fun z h => hz z h.1 h.2) hc0 hl
end P21481
