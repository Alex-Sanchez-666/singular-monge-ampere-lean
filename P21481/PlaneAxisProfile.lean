import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_axis_profile {M : ℝ → ℝ}
    (hu : ∀ x : ℝ, 0 ≤ U (x,0))
    (hm : ∀ᶠ r in atTop, 0 < M r)
    (hg : Tendsto (fun r => Real.log (M r)/Real.log r) atTop (𝓝 2))
    (hp : Tendsto (fun r => U (r,0)/M r) atTop (𝓝 1))
    (hn : Tendsto (fun r => U (-r,0)/M r) atTop (𝓝 1)) :
    ∃ A ≥ (0:ℝ), ∀ x : ℝ, |x|^5 ≤ A*(1+2*U (x/2,0))^3 := by
  have h : ∀ᶠ r : ℝ in atTop, r^5 ≤ (M r)^3 ∧ M r ≤ 2*U (r,0) ∧ M r ≤ 2*U (-r,0) := by
    filter_upwards [eventually_gt_atTop 1,hm,hg.eventually (lt_mem_nhds (show (5:ℝ)/3 < 2 by norm_num)),
      hp.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      hn.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with r hr hM h1 h2 h3
    have hr0 := zero_lt_one.trans hr
    have hlog := (lt_div_iff₀ (Real.log_pos hr)).mp h1
    refine ⟨?_,by linarith only [(lt_div_iff₀ hM).mp h2],by linarith only [(lt_div_iff₀ hM).mp h3]⟩
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    linarith
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  let K := 2*|R|
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨32+K^5,by positivity,?_⟩
  intro x
  have hx := hu (x/2)
  have h1 : 1 ≤ 1+2*U (x/2,0) := by linarith
  by_cases hs : |x| ≤ K
  · have h2 := pow_le_pow_left₀ (abs_nonneg x) hs 5
    exact h2.trans (le_trans (by linarith : K^5 ≤ 32+K^5)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)))
  have hr : R ≤ |x|/2 := by unfold K at hs; linarith [le_abs_self R]
  obtain ⟨h2,h3,h4⟩ := hR _ hr
  have h5 : M (|x|/2) ≤ 1+2*U (x/2,0) := by
    rcases le_total 0 x with hpos|hneg
    · rw [abs_of_nonneg hpos] at h3 ⊢
      linarith
    rw [abs_of_nonpos hneg,neg_div,neg_neg] at h4
    rw [abs_of_nonpos hneg,neg_div]
    linarith
  have h6 := h2.trans ((Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).monotone h5)
  linarith only [h6,show 0 ≤ K^5*(1+2*U (x/2,0))^3 by positivity]

end
end P21481
