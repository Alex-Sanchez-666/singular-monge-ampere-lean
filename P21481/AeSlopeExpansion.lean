import P21481.RegularPreimages
import P21481.InverseLinearError
import P21481.SingletonPoint
import P21481.AeDiffConvexInterior
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- Pull the regular derivative of the rotated inverse back to every
supporting slope near the base point. -/
theorem ae_slope_expansion {D : Set E} (ho : IsOpen D) (hc : ConvexOn ℝ D f) :
    ∀ᵐ x ∂μ, x ∈ D → ∃ p A, SlopeExpansion D f x p A := by
  obtain ⟨T,hT,ht⟩ := minty_inverse D f
  filter_upwards [ae_diff_convex_interior μ hc, contraction_regular_preimages μ hT] with x hd hreg
  intro hx
  obtain ⟨p,hp⟩ := slopes_nonempty ho hc hx
  have he := ht x hx p hp
  obtain ⟨L,hL⟩ := hreg (x+p) ⟨x,hx,p,hp,rfl⟩ he
  have hs : slopes D f x = {p} := by
    have hdx := hd (by rwa [ho.interior_eq])
    ext q
    exact ⟨fun hq => (gradient_eq_slope ho hx hdx hq).symm.trans
      (gradient_eq_slope ho hx hdx hp),fun hq => (mem_singleton_iff.mp hq).symm ▸ hp⟩
  refine ⟨p, (L.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E, ?_⟩
  intro ε hε
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp (inverse_linear_error hL hε)
  have hnear := (singleton_at_point ho hc hx hs).2.2 (r/2) (half_pos hr)
  have hv : Tendsto (fun v : E => x+v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun v : E => x+v) by fun_prop).tendsto 0
  filter_upwards [hv.eventually hnear, hv.eventually (ho.mem_nhds hx),
    ball_mem_nhds (0:E) (half_pos hr)] with v hq' hmem hv'
  intro q hq
  have hm : x+v+q ∈ mintyDomain D f := ⟨x+v,hmem,q,hq,rfl⟩
  have hb' : x+v+q ∈ ball (x+p) r := by
    rw [mem_ball,dist_eq_norm,show x+v+q-(x+p) = v+(q-p) by abel]
    rw [mem_ball,dist_zero_right] at hv'
    exact (norm_add_le _ _).trans_lt (by linarith [hq' q hq])
  have hh : ‖x+v+q-(x+p)-L.symm (T (x+v+q)-T (x+p))‖ ≤ ε * ‖T (x+v+q)-T (x+p)‖ :=
    hb ⟨hb',hm⟩
  rw [ht _ hmem _ hq,he,add_sub_cancel_left] at hh
  rw [sub_apply,ContinuousLinearMap.id_apply]
  change ‖q-p-(L.symm v-v)‖ ≤ _
  rwa [show q-p-(L.symm v-v) = x+v+q-(x+p)-L.symm v by abel]
end P21481
