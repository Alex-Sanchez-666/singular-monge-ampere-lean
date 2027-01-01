import P21481.PlanePhiJoint0
import P21481.PlanePhiJoint1
import P21481.PlanePhiJoint2
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_row_joint {c y P : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y) (p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => planeRow c P z.1 z.2) (y,p) ∧
    ContinuousAt (fun z : ℝ × ℝ => deriv (planeRow c P z.1) z.2) (y,p) ∧
    ContinuousAt (fun z : ℝ × ℝ => deriv (deriv (planeRow c P z.1)) z.2) (y,p) := by
  have hP := zero_lt_one.trans hp
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (y,p), 0 < z.1 := continuousAt_fst.eventually (lt_mem_nhds hy)
  refine ⟨(plane_phi_joint0 hc hy hP p).sub (plane_phi_joint0 hc hy one_pos p),?_,?_⟩
  · apply ((plane_phi_joint1 hc hy hP p).sub (plane_phi_joint1 hc hy one_pos p)).congr
    filter_upwards [hpos] with z hz
    exact (deriv_sub (planePhi_dp hc hz hP z.2) (planePhi_dp hc hz one_pos z.2)).symm
  apply ((plane_phi_joint2 hc hy hP p).sub (plane_phi_joint2 hc hy one_pos p)).congr
  filter_upwards [hpos] with z hz
  let F := fun r x => planePhi c r x z.1
  have hd (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (deriv (F r)) z.2 := by
    have h : 0 < 4*c*z.1 := by positivity
    have ht := (planeK_conv_dpp (Real.sqrt_pos.mpr h) hr z.2).differentiableAt
    rw [Real.sq_sqrt h.le] at ht
    exact ht
  have hh : deriv (planeRow c P z.1) = deriv (F P) - deriv (F 1) :=
    funext fun x => deriv_sub (planePhi_dp hc hz hP x) (planePhi_dp hc hz one_pos x)
  rw [hh]
  exact (deriv_sub (hd P hP) (hd 1 one_pos)).symm

end
end P21481
