import P21481.PlaneJointConv
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_phi_joint1 {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun x => planePhi c r x z.1) z.2) (y,p) := by
  let k : ℝ → ℝ → ℝ := (fun a => deriv (planeK a))
  let g := fun a : ℝ => 3/(2*a)
  have hk (a : ℝ) (ha : 0 < a) (x : ℝ) : ContinuousAt (Function.uncurry k) (a,x) := by
    let F := fun z : ℝ × ℝ => -3*z.1*z.2/(2*Real.sqrt (z.2^2+z.1)^5)
    have h : ContinuousAt F (a,x) := by
      unfold F
      fun_prop (disch := first | positivity | simp <;> positivity)
    apply h.congr
    filter_upwards [(show ContinuousAt Prod.fst (a,x) from continuousAt_fst).eventually (lt_mem_nhds ha)] with z hz
    exact (planeK_dp hz z.2).deriv.symm
  have hg (a : ℝ) (ha : 0 < a) : ContinuousAt g a := by
    unfold g
    fun_prop (disch := positivity)
  have hb (a : ℝ) (ha : 0 < a) (x : ℝ) : ‖k a x‖ ≤ g a := by
    exact planeK_dp_bound ha x
  have ht := plane_joint_conv k g hk hg hb hr (show 0 < 4*c*y by positivity) p
  have hf : ContinuousAt (fun z : ℝ × ℝ => (4*c*z.1,z.2)) (y,p) := by fun_prop
  apply (ht.comp (f := fun z : ℝ × ℝ => (4*c*z.1,z.2)) (x := (y,p)) hf).congr
  filter_upwards [(show ContinuousAt Prod.fst (y,p) from continuousAt_fst).eventually (lt_mem_nhds hy)] with z hz
  have ha : 0 < 4*c*z.1 := by positivity
  have h := (planeK_conv_dp (Real.sqrt_pos.mpr ha) hr z.2).2.deriv
  rw [Real.sq_sqrt ha.le] at h
  exact h.symm

end
end P21481
