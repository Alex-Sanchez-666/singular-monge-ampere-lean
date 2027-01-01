import P21481.MedianEscape
import P21481.MedianZoom
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {d : ℕ}

theorem medianZoom_interior (h : RangeTopology u X) (ho : IsOpen X) (hc : Convex ℝ X)
    (hm : gradient u 0 ∈ closure X) {a R : ℝ} (ha : 0 < a) (ha' : a < 1)
    (he : ∀ x : E, ‖x‖ = 1 → dist (medianZoom d u a x) (R • x) < R) :
    gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 := by
  apply median_escape h ho hc hm ha ha'
  intro x hx hx'
  have hi := he x hx
  rw [medianZoom,hx',sub_self,smul_zero,dist_zero_left,norm_smul,hx,mul_one,Real.norm_eq_abs] at hi
  exact hi.not_ge (le_abs_self _)

theorem medianZoom_interior_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : ι → ℝ} (hs : Tendsto s l (𝓝[>] 0))
    (h : RangeTopology u X) (ho : IsOpen X) (hc : Convex ℝ X)
    (hm : gradient u 0 ∈ closure X) {R : ℝ} (hr : 0 < R)
    (hl : TendstoUniformlyOn (fun i => medianZoom d u (s i)) (medianProfile d R) l
      (closedBall (0:E) 1)) :
    gradient u 0 ∈ X ∧ gradient (dualBall u) '' X = ball (0:E) 1 := by
  obtain ⟨i,h1,h2,h3⟩ := ((hs.eventually self_mem_nhdsWithin).and
    (((tendsto_nhds_of_tendsto_nhdsWithin hs).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
    (Metric.tendstoUniformlyOn_iff.mp hl R hr))).exists
  apply medianZoom_interior (d:=d) (R:=R) h ho hc hm (show 0 < s i from h1) h2
  intro x hx
  have hh := h3 x (mem_closedBall_zero_iff.mpr hx.le)
  rwa [medianProfile_sphere hx,dist_comm] at hh
end P21481
