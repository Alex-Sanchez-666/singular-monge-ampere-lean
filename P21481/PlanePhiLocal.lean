import P21481.PlaneConvDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planePhi_local {c y r M : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hr : 1 ≤ r) (hm : r ≤ M) (hs : Real.sqrt (4*c*y) ≤ M) (p : ℝ) :
    |planePhi c r p y| + y * |deriv (planePhi c r p) y| ≤ 1624*M^2/(1+|p|)^3 ∧
    |deriv (fun x => planePhi c r x y) p| ≤ 4872*M^2/(1+|p|)^4 := by
  let s := Real.sqrt (4*c*y)
  have ht : 0 < 4*c*y := by positivity
  have hr' := zero_lt_one.trans_le hr
  have hs' : 0 < s := Real.sqrt_pos.mpr ht
  have he : s^2 = 4*c*y := Real.sq_sqrt ht.le
  have hh : ∃ L, 1 ≤ L ∧ L ≤ M ∧
      |planePhi c r p y| ≤ 812*L^2/(L+|p|)^3 ∧
      |deriv (fun x => planePhi c r x y) p| ≤ 4872*L^2/(L+|p|)^4 := by
    rcases le_total r s with h|h
    · refine ⟨s,hr.trans h,hs,?_⟩
      unfold planePhi
      rw [← he]
      exact plane_conv_decay hr' h p
    have hswap : (fun x => planePhi c r x y) =
        fun x => ∫ q, planeK (r^2) (x-q) * planeK (s^2) q := by
      funext x
      rw [← integral_sub_left_eq_self (fun q => planeK (r^2) (x-q) * planeK (s^2) q) volume x]
      simp only [sub_sub_cancel,planePhi,he,mul_comm]
    refine ⟨r,hr,hm,?_⟩
    rw [show planePhi c r p y = _ from congrFun hswap p,hswap]
    exact plane_conv_decay hs' h p
  obtain ⟨L,hL,hLM,h1,h2⟩ := hh
  have hL' := zero_lt_one.trans_le hL
  have hpow := pow_le_pow_left₀ hL'.le hLM 2
  have hd (n : ℕ) := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|p|)
    (show 1+|p| ≤ L+|p| by linarith) n
  constructor
  · have hv := (planePhi_height_le hc hy hr' p).trans (le_abs_self _)
    refine (add_le_add h1 (hv.trans h1)).trans ?_
    rw [← add_div]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (hd 3)
  exact h2.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (hd 4))

end
end P21481
