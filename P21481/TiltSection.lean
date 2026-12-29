import P21481.PolarInclusion
open Set Metric
namespace P21481
variable {E : Type*} [MetricSpace E]

theorem tilt_section_open {w : E → ℝ} {e : E} {R : ℝ}
    (hw : ContinuousOn w (closedBall e R)) (hs : ∀ z ∈ sphere e R, 0 < w z) :
    IsOpen {z ∈ closedBall e R | w z < 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,hx'⟩
  have h : x ∈ ball e R := by
    rw [mem_ball]
    exact (mem_closedBall.mp hx).lt_of_ne fun he => hx'.not_ge (hs x (mem_sphere.mpr he)).le
  have hb := closedBall_mem_nhds_of_mem h
  exact Filter.inter_mem hb ((hw.continuousAt hb).preimage_mem_nhds (gt_mem_nhds hx'))

theorem tilt_section_frontier {w : E → ℝ} {e : E} {R : ℝ}
    (hw : ContinuousOn w (closedBall e R)) (hs : ∀ z ∈ sphere e R, 0 < w z) :
    ∀ x ∈ frontier {z ∈ closedBall e R | w z < 0}, 0 ≤ w x := by
  intro x hx
  have hm : x ∈ closedBall e R :=
    closure_minimal (fun _ hz => hz.1) isClosed_closedBall hx.1
  by_contra! h
  exact hx.2 (by rw [(tilt_section_open hw hs).interior_eq]; exact ⟨hm,h⟩)
end P21481
