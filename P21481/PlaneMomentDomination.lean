import P21481.PlaneRayGrowth
open Filter Topology
namespace P21481

theorem plane_moment_domination {q P : ℝ → ℝ}
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x)))
    (ht : Tendsto P atTop atTop)
    (hl : ∀ u : ℝ, Tendsto (fun R => q (P R*u)/R) atTop (𝓝 (u/2))) :
    ∀ᶠ R in atTop, ∀ u, |q (P R*u)/R| ≤ 8*(1+|u|)^2 := by
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0),
    ht.eventually hp.2.1,ht.eventually hn.2.1,
    (hl 1).eventually (gt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    (hl (-1)).eventually (lt_mem_nhds (show -(1:ℝ) < -1/2 by norm_num))]
    with R hr hP h1 h2 h3 h4
  rw [mul_one,div_lt_iff₀ hr] at h3
  rw [mul_neg_one,lt_div_iff₀ hr] at h4
  intro u
  have hs : Real.sqrt (1+|u|) ≤ 1+|u| :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [abs_nonneg u]⟩
  have he : (P R+|P R*u|)/P R = 1+|u| := by
    rw [abs_mul,abs_of_pos hP,add_div,div_self hP.ne',mul_div_cancel_left₀ _ hP.ne']
  have bound (z : ℝ) (hz : z ≤ R) :
      8*z*(1+|u|)*Real.sqrt (1+|u|) ≤ 8*(1+|u|)^2*R := by
    calc
      _ ≤ 8*R*(1+|u|)*Real.sqrt (1+|u|) := by gcongr
      _ ≤ 8*R*(1+|u|)*(1+|u|) := by gcongr
      _ = _ := by ring
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_le]
  have hu := h1 (P R*u)
  have hv := h2 (-(P R*u))
  rw [he] at hu
  rw [neg_neg,abs_neg,he] at hv
  exact ⟨neg_le.mp (hv.trans (bound _ (by linarith))),hu.trans (bound _ (by linarith))⟩
end P21481
