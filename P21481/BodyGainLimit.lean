import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bodyGain_tendsto {ι : Type*} {l : Filter ι} {A : ι → NonemptyCompacts E}
    {K : NonemptyCompacts E} {z : ι → E} {x : E} (v : ℝ)
    (hA : Tendsto A l (𝓝 K)) (hz : Tendsto z l (𝓝 x))
    (hc : ContinuousAt (fun y => bodyGain K y v) x) :
    Tendsto (fun i => bodyGain (A i) (z i) v) l (𝓝 (bodyGain K x v)) := by
  have h := hc.tendsto.comp hz
  have hd : Tendsto (fun i => dist (A i) K * ‖z i‖) l (𝓝 0) := by
    simpa using (hA.dist (tendsto_const_nhds (x := K))).mul hz.norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun i => bodyGain K (z i) v - dist (A i) K * ‖z i‖)
    (h := fun i => bodyGain K (z i) v + dist (A i) K * ‖z i‖)
    (by simpa only [sub_zero, Function.comp_def] using h.sub hd)
    (by simpa only [add_zero, Function.comp_def] using h.add hd) ?_ ?_
  · intro i
    have he := bodyGain_le_dist K (A i) (z i) v
    rw [dist_comm] at he
    exact sub_le_iff_le_add.mpr he
  exact fun i => bodyGain_le_dist (A i) K (z i) v

end P21481
