import P21481.Regions
import P21481.PlaneLocalTransfer
open Metric Set Filter Topology
namespace P21481

theorem median_image_limit {ι A E : Type*} [MetricSpace E]
    {l : Filter ι} {F : ι → A → E} {g : A → E} {s : Set A}
    (h : TendstoUniformlyOn F g l s) :
    Tendsto (fun i => hausdorffDist (F i '' s) (g '' s)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (half_pos hε)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨g x,mem_image_of_mem g hx,(dist_comm _ _).trans_le (hi x hx).le⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨F i x,mem_image_of_mem _ hx,(hi x hx).le⟩
end P21481
