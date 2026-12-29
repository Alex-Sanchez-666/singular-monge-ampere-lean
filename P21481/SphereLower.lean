import P21481.ShortRayBound
import P21481.MovingZeroLimit
import P21481.NoGlobalZeroRay
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem low_dimension_sphere_lower (μ : Measure E) [μ.IsAddHaarMeasure]
    {d : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3) (he : Module.finrank ℝ E = d)
    (ho : IsOpen D) (h0 : (0:E) ∈ D) (hc : ConvexOn ℝ D u) (hu : u 0 = 0)
    (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {L : ℝ} (hL : 0 < L)
    (hs : ∀ᶠ x in 𝓝 (0:E), ∀ p ∈ slopes D u x, ‖p‖ ≤ L*‖x‖^(1/(d:ℝ))) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ w : E, ‖w‖ = 1 → (r^d) • w ∈ D →
      ∀ p ∈ slopes D u ((r^d) • w), c*r ≤ ‖p‖ := by
  subst d
  let d := Module.finrank ℝ E
  have hd0 : 0 < d := by unfold d; omega
  by_contra! h
  have H (ε : ℝ) (hε : 0 < ε) := h (ε^2) ε (by positivity) hε
  choose! r hr hr' w hw hw' p hp hp' using H
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  let l := (F : Filter ℝ)
  have hF : l ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have he : ∀ᶠ ε in l, 0 < ε := hF self_mem_nhdsWithin
  have hi : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := hF.trans nhdsWithin_le_nhds
  have hr0 : Tendsto r l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hi (he.mono fun ε h => (hr ε h).le) (he.mono fun ε h => (hr' ε h).le)
  let s := fun ε => ε * r ε
  have hst : Tendsto s l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hi.mul hr0,he.mono fun ε h => mul_pos h (hr ε h)⟩
  obtain ⟨θ,hθ,hwlim⟩ := compact_ultralimit F (isCompact_sphere (0:E) 1)
    (f:=w) (he.mono fun ε h => by simpa using hw ε h)
  have hG : (F.map s : Filter ℝ) ≤ 𝓝[>] 0 := hst
  obtain ⟨U,ht⟩ := tangent_point_limit hd0 ho h0 hc hu hn hL hs hG
  obtain ⟨hcv,hU,_⟩ := tangent_limit_geometry hd0 ho h0 hc hu hn hG ht
  obtain ⟨m,hm,hl⟩ := tangent_limit_mass μ hd0 ho h0 hc hL hs hma hG ht
  apply no_global_zero_ray μ hd hd3 hcv hU hm hl (w:=θ) (by simpa using hθ)
  intro t ht0
  apply le_antisymm _ (hU _)
  have hlim : Tendsto (fun ε => tangentScale d (s ε) u (t • θ)) l (𝓝 (U (t • θ))) :=
    (ht _).comp (show Tendsto s l (F.map s : Filter ℝ) from le_rfl)
  obtain ⟨M,_,hb⟩ := tangent_local_bounds hd0 ho h0 hc hL hs (isCompact_singleton (x:=t • θ))
  have ht' : Tendsto (fun ε : ℝ => ε^d*t) l (𝓝 0) := by
    simpa [hd0.ne'] using (hi.pow d).mul_const t
  refine moving_zero_limit (V:=fun ε => tangentDomain d (s ε) D)
    (v:=fun ε => tangentScale d (s ε) u) hlim (hwlim.const_smul t)
    (show Tendsto (fun ε => ε*t) l (𝓝 0) by simpa using hi.mul_const t) (M:=M) ?_ ?_
  · filter_upwards [hst.eventually hb] with ε hε
    obtain ⟨_,⟨q,hq⟩,hbq⟩ := hε _ (mem_singleton _)
    exact ⟨q,hq,hbq _ hq⟩
  filter_upwards [he,ht'.eventually (gt_mem_nhds zero_lt_one)] with ε hε hsmall
  exact short_ray_bound hc h0 hu (hw ε hε) (hr ε hε) hε ht0 hsmall.le
    (hw' ε hε) (hp ε hε) (hp' ε hε).le
end P21481
