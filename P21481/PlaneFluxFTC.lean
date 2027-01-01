import P21481.PlaneAverage
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeFlux_origin (c P : ℝ) {H : ℝ → ℝ → ℝ}
    (hd : ∀ p, Differentiable ℝ (H p)) :
    (∫ p, planeFlux c P (planeAverage H) p 0) = 0 := by
  simp only [planeFlux,fun p => (planeAverage_dy p (hd p) 0).deriv,neg_zero,
    sub_self,zero_div,mul_zero,planeAverage_zero,integral_zero]

theorem planeFlux_ftc {G I : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : G 0 = 0) (hz : Tendsto G (𝓝[>] 0) (𝓝 0))
    (ht : Tendsto G atTop (𝓝 0))
    (hd : ∀ y > 0, HasDerivAt G (c * I y) y) (hi : IntegrableOn I (Ioi 0)) :
    (∫ y in Ioi 0, I y) = 0 := by
  have h : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,hg]
    exact hz
  have hm := integral_Ioi_of_hasDerivAt_of_tendsto (f':=fun y => c * I y)
    h (fun y hy => hd y hy) (hi.const_mul c) ht
  rw [integral_const_mul,hg,sub_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left hc.ne'

end
end P21481
