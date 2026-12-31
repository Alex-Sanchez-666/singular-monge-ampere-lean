import P21481.EulerFirstIntegral
import P21481.TwoPowerCoefficient
namespace P21481

theorem euler_vanish {f g h : ℝ → ℝ} {a b κ C : ℝ}
    (hab : a ≠ b) (ha : a ≠ κ) (hb : b ≠ κ)
    (hf : ∀ r > 0, HasDerivAt f (g r) r)
    (hg : ∀ r > 0, HasDerivAt g (h r) r)
    (he : ∀ r > 0, r^2*h r + (1-a-b)*r*g r + a*b*f r = 0)
    (hc : ∀ r > 0, |f r| ≤ C*r^κ) : ∀ r > 0, f r = 0 := by
  obtain ⟨A,hA⟩ := euler_first_integral hf hg he
  obtain ⟨B,hB⟩ := euler_first_integral (a := b) (b := a) hf hg (fun r hr => by
    linarith [he r hr])
  have hh (r : ℝ) (hr : 0 < r) : A*r^a + (-B)*r^b = (a-b)*f r := by
    linarith [hA r hr,hB r hr]
  have hu (r : ℝ) (hr : 0 < r) : |A*r^a + (-B)*r^b| ≤ (|a-b| * C)*r^κ := by
    rw [hh r hr,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc r hr) (abs_nonneg _)
  have hz := two_power_coefficient hab ha hu
  have hz' := two_power_coefficient (A := -B) (B := A) (C := |a-b| * C) hab.symm hb
    (fun r hr => by rw [add_comm]; exact hu r hr)
  intro r hr
  have h' := hh r hr
  rw [hz,hz',zero_mul,zero_mul,add_zero] at h'
  exact (mul_eq_zero.mp h'.symm).resolve_left (sub_ne_zero.mpr hab)

end P21481
