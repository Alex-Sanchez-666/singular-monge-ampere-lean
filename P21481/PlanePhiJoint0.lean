import P21481.PlaneJointConv
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_phi_joint0 {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => planePhi c r z.2 z.1) (y,p) := by
  let k : ℝ → ℝ → ℝ := planeK
  let g := fun a : ℝ => 4/Real.sqrt a
  have hk (a : ℝ) (ha : 0 < a) (x : ℝ) : ContinuousAt (Function.uncurry k) (a,x) := by
    unfold Function.uncurry k planeK
    fun_prop (disch := first | positivity | simp <;> positivity)
  have hg (a : ℝ) (ha : 0 < a) : ContinuousAt g a := by
    unfold g
    fun_prop (disch := positivity)
  have hb (a : ℝ) (ha : 0 < a) (x : ℝ) : ‖k a x‖ ≤ g a := by
    have h := planeK_uniform (Real.sqrt_pos.mpr ha) x
    rw [Real.sq_sqrt ha.le] at h
    rw [Real.norm_eq_abs,abs_of_pos (planeK_pos ha x)]
    exact h
  have ht := plane_joint_conv k g hk hg hb hr (show 0 < 4*c*y by positivity) p
  have hf : ContinuousAt (fun z : ℝ × ℝ => (4*c*z.1,z.2)) (y,p) := by fun_prop
  exact ht.comp (f := fun z : ℝ × ℝ => (4*c*z.1,z.2)) (x := (y,p)) hf

end
end P21481
