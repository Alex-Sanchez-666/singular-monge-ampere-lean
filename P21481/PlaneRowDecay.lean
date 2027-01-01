import P21481.PlanePhiLargeDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_row_decay {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y) (p : ℝ) :
    let s := Real.sqrt (4*c*y)
    |deriv (planeRow c P y) p| * (1+s+|p|)^3 ≤ 80000*P^2 := by
  let s := Real.sqrt (4*c*y)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have he : s^2 = 4*c*y := Real.sq_sqrt (by positivity)
  have hP := zero_lt_one.trans hp
  by_cases h : P ≤ s
  · have hu := planePhi_upper_dp hc hy hp h he p
    change |deriv (planeRow c P y) p| ≤ _ at hu
    have ha := (le_div_iff₀ (by positivity : 0 < (s+|p|)^4)).mp hu
    have hb : (1+s+|p|)^3 ≤ (2*(s+|p|))^3 := by
      gcongr
      linarith [abs_nonneg p]
    have hd : |deriv (planeRow c P y) p| * (1+s+|p|)^3 ≤ 80000*P^2 := by
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < s+|p|)).mp
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (abs_nonneg (deriv (planeRow c P y) p)))
        (show 0 ≤ s+|p| by positivity)
      linarith only [h1,ha,mul_le_mul_of_nonneg_left hp.le (show 0 ≤ P*s by positivity),
        show 0 ≤ P^2*|p| by positivity,show 0 ≤ P*s by positivity]
    exact hd
  have hsP := (lt_of_not_ge h).le
  have hd (r : ℝ) (hr : 1 ≤ r) (hrp : r ≤ P) :
      |deriv (fun x => planePhi c r x y) p| * (1+s+|p|)^3 ≤ 40000*P^2 := by
    let L := max r s
    have hl : 1 ≤ L := hr.trans (le_max_left _ _)
    have hlp : L ≤ P := max_le hrp hsP
    have hl0 := zero_lt_one.trans_le hl
    have hr0 := zero_lt_one.trans_le hr
    have hh : |deriv (fun x => planePhi c r x y) p| ≤ 4872*L^2/(L+|p|)^4 := by
      rcases le_total s r with hsr|hrs
      · unfold L
        rw [max_eq_left hsr]
        exact plane_phi_small_decay hc hy hr0 hsr p
      unfold L
      rw [max_eq_right hrs]
      exact plane_phi_large_decay hc hy hr0 hrs he p
    have hb : (1+s+|p|)^3 ≤ (2*(L+|p|))^3 := by
      gcongr
      linarith [show s ≤ L from le_max_right _ _,abs_nonneg p]
    refine (mul_le_mul hh hb (by positivity) (by positivity)).trans ?_
    have hh' : 4872*L^2/(L+|p|)^4*(2*(L+|p|))^3 = 38976*L^2/(L+|p|) := by
      field_simp; ring
    rw [hh']
    apply (div_le_iff₀ (by positivity : 0 < L+|p|)).mpr
    have hsq : L^2 ≤ P^2 := by gcongr
    linarith [sq_nonneg P,mul_le_mul_of_nonneg_left hl (sq_nonneg P),show 0 ≤ P^2*|p| by positivity]
  have hh : deriv (planeRow c P y) p = _ :=
    deriv_sub (planePhi_dp hc hy hP p) (planePhi_dp hc hy one_pos p)
  change |deriv (planeRow c P y) p| * (1+s+|p|)^3 ≤ 80000*P^2
  rw [hh]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [add_mul]
  linarith only [hd P hp.le le_rfl,hd 1 le_rfl hp.le]

end
end P21481
