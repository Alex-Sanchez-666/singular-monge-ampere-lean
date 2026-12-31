import P21481.ModelRadial
namespace P21481

theorem power_bound_vanish {a κ C A : ℝ} (hne : a ≠ κ)
    (h : ∀ r : ℝ, 0 < r → |A| * r^a ≤ C * r^κ) : A = 0 := by
  by_contra ha
  have hp := abs_pos.mpr ha
  have hc : 0 < C := by simpa using (lt_of_lt_of_le
    (show 0 < |A| * (1:ℝ)^a by positivity) (h 1 one_pos))
  let v := |A| / (C+1)
  have hv : 0 < v := by unfold v; positivity
  let r := v ^ (κ-a)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : r^(κ-a) = v := by
    unfold r
    rw [← Real.rpow_mul hv.le, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), Real.rpow_one]
  have hb : |A| ≤ C * r^(κ-a) := by
    rw [Real.rpow_sub hr,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < r^a)]
    exact h r hr
  rw [he,show v = |A| / (C+1) from rfl,← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < C+1)] at hb
  nlinarith

theorem two_power_coefficient {a b κ C A B : ℝ} (hab : a ≠ b) (ha : a ≠ κ)
    (h : ∀ r : ℝ, 0 < r → |A*r^a + B*r^b| ≤ C*r^κ) : A = 0 := by
  have hn : (2:ℝ)^a - 2^b ≠ 0 :=
    sub_ne_zero.mpr (mt (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp hab)
  suffices (2^a - 2^b) * A = 0 from (mul_eq_zero.mp this).resolve_left hn
  apply power_bound_vanish (C := C*2^κ + 2^b*C) ha
  intro r hr
  have he : (2^a - 2^b) * A * r^a =
      (A*(2*r)^a+B*(2*r)^b) - 2^b*(A*r^a+B*r^b) := by
    simp only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    ring
  rw [← abs_of_pos (by positivity : 0 < r^a),← abs_mul,he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
  have hh := h (2*r) (by positivity)
  rw [Real.mul_rpow (z := κ) (by norm_num) hr.le] at hh
  linarith [mul_le_mul_of_nonneg_left (h r hr) (by positivity : 0 ≤ (2:ℝ)^b)]

end P21481
