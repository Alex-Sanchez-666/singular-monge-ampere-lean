import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481

theorem real_joint_local_limit {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {F : ℝ → X → Y} {f : X → Y} (hf : Continuous f) :
    TendstoLocallyUniformly F f atTop ↔ ∀ x,
      Tendsto (fun p : ℝ × X => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  rw [Metric.tendstoLocallyUniformly_iff]
  constructor
  · intro h x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨s,hs,hn⟩ := h (ε/2) (by positivity) x
    have hy := Metric.tendsto_nhds.mp (hf.tendsto x) (ε/2) (by positivity)
    filter_upwards [tendsto_fst.eventually hn, tendsto_snd.eventually hs,
      tendsto_snd.eventually hy] with ⟨i,y⟩ hi hys hyd
    exact lt_of_le_of_lt (dist_triangle _ (f y) _) (by
      rw [dist_comm (F i y)]
      exact (add_lt_add (hi y hys) hyd).trans_le (add_halves ε).le)
  · intro h ε hε x
    obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp
      (Metric.tendsto_nhds.mp (h x) (ε/2) (by positivity))
    have hy := Metric.tendsto_nhds.mp (hf.tendsto x) (ε/2) (by positivity)
    refine ⟨_,inter_mem ht hy, ?_⟩
    filter_upwards [hs] with i hi
    rintro y ⟨hyt,hyd⟩
    have hd : dist (F i y) (f x) < ε/2 := hst (a := (i,y)) ⟨hi,hyt⟩
    exact lt_of_le_of_lt (dist_triangle _ (f x) _) (by
      rw [dist_comm (f x)]
      exact (add_lt_add hyd hd).trans_le (add_halves ε).le)

end P21481
