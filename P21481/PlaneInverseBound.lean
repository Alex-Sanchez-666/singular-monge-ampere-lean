import P21481.PlaneGreenOfProfile
open Set Filter Topology
namespace P21481

theorem plane_inverse_bound {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hz : U (0,0) = 0) (hn : ∀ x, 0 ≤ U (x,0))
    (hm : ∀ᶠ r in atTop, 0 < M r)
    (hg : Tendsto (fun r => Real.log (M r)/Real.log r) atTop (𝓝 2))
    (hp : Tendsto (fun r => U (r,0)/M r) atTop (𝓝 1))
    (hneg : Tendsto (fun r => U (-r,0)/M r) atTop (𝓝 1))
    (h : PlaneCoordinates U X Y T)
    {D : ℝ} (hd : 0 ≤ D) (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|)) :
    ∃ K ≥ (0:ℝ), ∀ p y, |T p y| ≤ K*(1+|p|+|y|)^2 := by
  obtain ⟨A,ha,hl⟩ := plane_axis_profile hn hm hg hp hneg
  exact plane_maximizer_growth h (by positivity : 0 ≤ 1+A) (by positivity : 0 ≤ 4*(1+D))
    (plane_axis_weaken ha hn hl) (plane_axis_upper hd hz h.support hv)
end P21481
