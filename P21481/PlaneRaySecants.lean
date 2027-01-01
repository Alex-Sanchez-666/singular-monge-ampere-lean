import P21481.PlaneAxisProfile
open Filter Topology
namespace P21481

theorem plane_ray_secants {g X M : ℝ → ℝ} (hs : ∀ x y, g x + X x*(y-x) ≤ g y)
    (hz : g 0 = 0) (hm : ∀ᶠ r in atTop, 0 < M r)
    (hg : ∀ a : ℝ, Tendsto (fun r => g (a*r)/M r) atTop (𝓝 (a^2))) :
    ∀ᶠ r in atTop, M r ≤ 2*(X r*r) ∧ X r*r ≤ 3*M r ∧ 4*X r < X (8*r) := by
  have hu := (hg (3/2)).sub (hg 1)
  have hl := (hg 8).sub (hg 6)
  filter_upwards [hm,eventually_gt_atTop 0,
    (hg 1).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1^2 by norm_num)),
    hu.eventually (gt_mem_nhds (show (3/2:ℝ)^2-1^2 < 3/2 by norm_num)),
    hl.eventually (lt_mem_nhds (show (24:ℝ) < 8^2-6^2 by norm_num))] with r hM hr h1 h2 h3
  simp only [one_mul,← sub_div] at h1 h2 h3
  have ha := (lt_div_iff₀ hM).mp h1
  have hb := (div_lt_iff₀ hM).mp h2
  have hc := (lt_div_iff₀ hM).mp h3
  have hd : X r*r ≤ 3*M r := by linarith only [hs r (3/2*r),hb]
  refine ⟨by linarith only [hs r 0,hz,ha],hd,?_⟩
  apply (mul_lt_mul_iff_left₀ hr).mp
  linarith only [hs (8*r) (6*r),hc,hd]
end P21481
