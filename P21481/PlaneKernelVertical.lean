import P21481.PlaneKernel
open Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dy {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (p : ℝ) :
    HasDerivAt (fun t => planeK (4*c*t) p)
      (4*c*(2*p^2-4*c*y)/(4*Real.sqrt (p^2+4*c*y)^5)) y := by
  unfold planeK
  have hp : 0 < p^2+4*c*y := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hd := (hasDerivAt_id' y).const_mul (4*c)
  have hq := HasDerivAt.const_add (p^2) hd
  have h := HasDerivAt.sqrt hq hp.ne'
  convert hd.div ((h.pow 3).const_mul 2) (by dsimp; positivity) using 1
  norm_num
  field_simp
  try simp only [Real.sq_sqrt hp.le]
  ring

theorem planeK_dyy {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (p : ℝ) :
    HasDerivAt (deriv (fun t => planeK (4*c*t) p))
      ((4*c)^2*(3*(4*c*y)-12*p^2)/(8*Real.sqrt (p^2+4*c*y)^7)) y := by
  have hp : 0 < p^2+4*c*y := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hd := (hasDerivAt_id' y).const_mul (4*c)
  have hq := HasDerivAt.const_add (p^2) hd
  have h := HasDerivAt.sqrt hq hp.ne'
  have hn := ((hasDerivAt_const y (2*p^2)).sub hd).const_mul (4*c)
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t => 4*c*(2*p^2-4*c*t)/
    (4*Real.sqrt (p^2+4*c*t)^5)) ?_ ?_
  · convert hn.div ((h.pow 5).const_mul 4) (by dsimp; positivity) using 1
    norm_num
    field_simp
    try simp only [Real.sq_sqrt hp.le]
    ring
  filter_upwards [lt_mem_nhds hy] with t ht
  exact (planeK_dy hc ht p).deriv

end
end P21481
