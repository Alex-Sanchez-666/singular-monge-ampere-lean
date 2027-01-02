import P21481.BLHessianMin
import P21481.BLSecondPoint
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

theorem bl_local_lower (hf : ContDiff ℝ 2 F)
    (hp : ∀ x v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) x v,v⟫) (R : ℝ) :
    ∃ m > (0:ℝ), ∀ x ∈ ball (0:E) R, ∀ v : E, ‖v‖ ≤ R →
      m * ‖v‖^2 ≤ F (x+v) + F (x-v) - 2*F x := by
  obtain ⟨m,hm,h⟩ := bl_hessian_min hf hp (2*R)
  refine ⟨m,hm,?_⟩
  intro x hx v hv
  obtain ⟨y,z,hy,hz,he⟩ := bl_second_pair hf x v
  have hs (w : E) (hw : ‖w-x‖ ≤ ‖v‖) : w ∈ closedBall (0:E) (2*R) :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_le_norm_sub_add w x,mem_ball_zero_iff.mp hx])
  linarith [h y (hs y hy) v,h z (hs z hz) v]

omit [FiniteDimensional ℝ E] in
theorem bl_local_remainder (hf : ContDiff ℝ 2 F) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:E), |F (x+v) + F (x-v) - 2*F x - lineSecond F x v| ≤ ε * ‖v‖^2 := by
  let H := fderiv ℝ (fderiv ℝ F)
  have hc : Continuous H :=
    ((hf.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
  have ht : Continuous (fun y => ‖H y - H x‖) := by
    exact Continuous.norm (f := fun y => H y - H x) (hc.sub continuous_const)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ((ht.tendsto x).eventually
    (gt_mem_nhds (show ‖H x - H x‖ < ε by rw [sub_self]; exact lt_of_eq_of_lt ContinuousLinearMap.opNorm_zero hε)))
  filter_upwards [ball_mem_nhds (0:E) hδ] with v hv
  have hl (y : E) (hy : ‖y-x‖ ≤ ‖v‖) :
      |lineSecond F y v - lineSecond F x v| ≤ ε * ‖v‖^2 := by
    have hb : ‖H y - H x‖ ≤ ε := by
      exact le_of_lt (h (show dist y x < δ by rw [dist_eq_norm]; exact hy.trans_lt (mem_ball_zero_iff.mp hv)))
    have ha := ((H y - H x) v).le_opNorm v
    have hh := ((H y - H x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [sq,← mul_assoc,← Real.norm_eq_abs]
    exact ha.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  obtain ⟨y,z,hy,hz,he⟩ := bl_second_pair hf x v
  rw [he,abs_le]
  constructor <;> linarith [(abs_le.mp (hl y hy)).1,(abs_le.mp (hl y hy)).2,
    (abs_le.mp (hl z hz)).1,(abs_le.mp (hl z hz)).2]
end P21481
