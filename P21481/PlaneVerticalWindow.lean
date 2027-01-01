import P21481.PlaneWindowPower
import P21481.PlaneLowScale
namespace P21481

theorem plane_vertical_window {Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {D K : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ K)
    (hv : ∀ x y : ℝ, |Y (x,y)|^32 ≤ D*(1+|x|+|y|))
    (hi : ∀ p v, |T p v| ≤ K*(1+|p|+|v|)^2)
    {P H A : ℝ} (hp : 1 ≤ P) (hh : 0 < H)
    (ha : 0 < A) (hl : 1 ≤ A^8*P) (hu : H^2 ≤ P^3)
    (t : ℝ) (ht : 1 ≤ t) (p v : ℝ) (hb : |p| ≤ 2*(t*P)) (hy : |v| ≤ H) :
    |Y (T p v,v)| ≤ (1+D*(1+K)*16)*(A*P/Real.sqrt H)*t := by
  obtain ⟨hH,hP⟩ := plane_low_scale hp hh hl hu
  have hp' := zero_lt_one.trans_le hp
  have ht' := zero_lt_one.trans_le ht
  have h := plane_window_power hp hk ht hb (hy.trans hH) (hi p v)
  have hc : D*(1+K)*16 ≤ (1+D*(1+K)*16)^32 :=
    (le_add_of_nonneg_left zero_le_one).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1+D*(1+K)*16 by exact le_add_of_nonneg_right (by positivity)) (by decide : 1 ≤ 32))
  have hs : P^4 ≤ (A*P/Real.sqrt H)^32 := by
    rw [show (32:ℕ) = 8*4 by decide,pow_mul]
    exact pow_le_pow_left₀ hp'.le hP _
  apply le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ D*((1+K)*16*t^2*P^4) :=
      (hv _ _).trans (mul_le_mul_of_nonneg_left h hd)
    _ = D*(1+K)*16*P^4*t^2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hc hs (by positivity) (by positivity))
      (pow_le_pow_right₀ ht (by decide)) (by positivity) (by positivity)
end P21481
