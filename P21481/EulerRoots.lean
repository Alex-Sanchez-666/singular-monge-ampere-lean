import P21481.ModelRadial
namespace P21481

theorem degree_gap {d : ℕ} (hd : 1 < d) (j : ℕ) :
    (j:ℝ)*(j+(d:ℝ)-2) ≠ (d:ℝ)+1 := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  by_cases hj : j ≤ 1
  · interval_cases j <;> push_cast <;> linarith
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j:ℝ)+d-2 by linarith)]

theorem euler_roots {d : ℕ} (hd : 1 < d) (j : ℕ) :
    ∃ a b : ℝ, a ≠ b ∧ a + b = (d:ℝ)⁻¹ ∧ a*b = -((j:ℝ)*(j+(d:ℝ)-2)/d) ∧
      a ≠ 1+(d:ℝ)⁻¹ ∧ b ≠ 1+(d:ℝ)⁻¹ := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hp : (0:ℝ) < d := by linarith
  let p := (d:ℝ)⁻¹
  let q := (j:ℝ)*(j+(d:ℝ)-2)/d
  have hp' : 0 < p := inv_pos.mpr hp
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (by positivity) (by linarith)) hp.le
  let s := Real.sqrt (p^2+4*q)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs' : s^2 = p^2+4*q := Real.sq_sqrt (by positivity)
  have hne : q ≠ 1+p := by
    unfold q p
    intro h
    apply degree_gap hd j
    rw [(div_eq_iff hp.ne').mp h,add_mul,inv_mul_cancel₀ hp.ne',one_mul]
  change ∃ a b : ℝ, a ≠ b ∧ a+b = p ∧ a*b = -q ∧ a ≠ 1+p ∧ b ≠ 1+p
  refine ⟨(p+s)/2,(p-s)/2,by linarith,by ring,by nlinarith,?_,by linarith⟩
  intro he
  apply hne
  have hh : s = p+2 := by linarith
  rw [hh] at hs'
  nlinarith

end P21481
