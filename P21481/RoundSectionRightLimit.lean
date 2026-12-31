import P21481.BodyImageLimit
import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise

theorem round_section_right_limit (B : ℝ → NonemptyCompacts E) {r β : ℝ} (hr : 0 < r)
    (h : ∀ v > 0, (B v:Set E) = closedBall 0 (r * v ^ β)) (v : ℝ) (hv : 0 < v) :
    Tendsto B (𝓝[>] v) (𝓝 (B v)) := by
  let I := ContinuousLinearMap.id ℝ E
  have he (s : ℝ) (hs : 0 < s) : bodyImage (s ^ β • I) (B 1) = B s := by
    apply NonemptyCompacts.ext
    change s ^ β • (B 1:Set E) = (B s:Set E)
    rw [h 1 one_pos,Real.one_rpow,mul_one,h s hs,smul_closedBall _ _ hr.le,
      smul_zero,Real.norm_of_nonneg (Real.rpow_pos_of_pos hs β).le,mul_comm]
  have ht : Tendsto (fun s : ℝ => s ^ β • I) (𝓝[>] v) (𝓝 (v ^ β • I)) :=
    ((tendsto_id.rpow_const (Or.inl hv.ne')).smul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  rw [← he v hv]
  refine ((bodyImage_continuous.tendsto _).comp (ht.prodMk_nhds
    (tendsto_const_nhds (x := B 1)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact he s (hv.trans hs)

end P21481
