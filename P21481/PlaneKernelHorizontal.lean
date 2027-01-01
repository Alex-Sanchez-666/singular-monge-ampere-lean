import P21481.PlaneKernel
open Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dp {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (planeK a) (-3*a*p/(2*Real.sqrt (p^2+a)^5)) p := by
  change HasDerivAt (fun p => a / (2 * Real.sqrt (p^2+a)^3)) _ p
  have hp : 0 < p^2+a := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hq : HasDerivAt (fun x : ℝ => x^2+a) (2*p) p := by
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
      HasDerivAt.add_const a ((hasDerivAt_id' p).pow 2)
  have h := HasDerivAt.sqrt hq hp.ne'
  convert (hasDerivAt_const p a).div ((h.pow 3).const_mul 2) (by dsimp; positivity) using 1
  norm_num
  field_simp

theorem planeK_dpp {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (deriv (planeK a))
      ((15*a*p^2-3*a*(p^2+a))/(2*Real.sqrt (p^2+a)^7)) p := by
  have hp : 0 < p^2+a := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have hq : HasDerivAt (fun x : ℝ => x^2+a) (2*p) p := by
    simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
      HasDerivAt.add_const a ((hasDerivAt_id' p).pow 2)
  have h := HasDerivAt.sqrt hq hp.ne'
  rw [show deriv (planeK a) = _ from funext (fun x => (planeK_dp ha x).deriv)]
  convert ((hasDerivAt_id' p).const_mul (-3*a)).div
    ((h.pow 5).const_mul 2) (by dsimp; positivity) using 1
  norm_num
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  ring

end
end P21481
