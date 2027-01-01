import P21481.FastDomain
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E]

theorem crossing_continuous_of_values {μ : Measure E} {V : Submodule ℝ E}
    {D : ℝ → Set E} {u : ℝ → E → ℝ} {H r : ℝ → ℝ} {z : E} {I : Set ℝ}
    (hf : ∀ i ∈ I, FastDomain μ V (D i) (u i) (H i) ∧ UnitCrossing (D i) (u i) z (r i))
    (ht : ∀ i ∈ I, ∀ x ∈ D i, (∀ᶠ j in 𝓝[I] i, x ∈ D j) ∧
      Tendsto (fun j => u j x) (𝓝[I] i) (𝓝 (u i x))) : ContinuousOn r I := by
  intro i hi
  obtain ⟨f,h⟩ := hf i hi
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨s,hs,hr⟩ := exists_between (max_lt ha h.pos)
    obtain ⟨hm,hl⟩ := ray_below_one f.convex f.center f.zero
      ((le_max_right _ _).trans hs.le) hr h.mem h.level.le
    obtain ⟨hd,hv⟩ := ht i hi _ hm
    filter_upwards [self_mem_nhdsWithin,hd,hv.eventually (Iio_mem_nhds hl)] with j hj h1 h2
    obtain ⟨g,hg⟩ := hf j hj
    exact ((le_max_left _ _).trans_lt hs).trans_le
      (hg.upper g.convex g.center g.zero h1 (show u j (s • z) < 1 from h2).le)
  intro b hb
  have hcont : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
  have hh : ∀ᶠ t : ℝ in 𝓝[>] (r i), t • z ∈ D i :=
    (hcont.continuousWithinAt.tendsto).eventually (f.opened.mem_nhds h.mem)
  obtain ⟨t,h1,h2,h3⟩ := (hh.and ((show ∀ᶠ t : ℝ in 𝓝[>] (r i), r i < t from self_mem_nhdsWithin).and
    (eventually_lt_nhds hb |>.filter_mono nhdsWithin_le_nhds))).exists
  have hhi : 1 < u i (t • z) := lt_of_not_ge (fun h4 =>
    (show r i < t from h2).not_ge (h.upper f.convex f.center f.zero h1 h4))
  obtain ⟨_,hv⟩ := ht i hi _ h1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (Ioi_mem_nhds hhi)] with j hj hv'
  obtain ⟨g,hg⟩ := hf j hj
  apply lt_of_le_of_lt _ h3
  by_contra! hlt
  exact (show 1 < u j (t • z) from hv').not_ge
    (ray_below_one g.convex g.center g.zero (h.pos.trans (show r i < t from h2)).le
      hlt hg.mem hg.level.le).2.le

end P21481
