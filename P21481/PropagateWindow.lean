import P21481.MidpointControl
namespace P21481

theorem propagate_window {P : ℝ → ℝ} {b q p δ : ℝ} (hb : 1 ≤ b)
    (hs : ∀ t > 0, P (t*2) ≤ b * P t) (hn : ∀ t > 0, 0 ≤ P t)
    (hq : 0 < q) (hd : δ < 1/2) (hsmall : 10*q ≤ δ)
    (hpos : 0 < p) {m : ℕ} (hbN : b^(m+m) ≤ 1+q)
    (htest : ∀ s > 0, (∀ n : ℤ, n.natAbs ≤ m → |P (s * 2^n) / P s - 1| ≤ 6*q) →
      |P s - p| < δ/2*p) (t : ℝ) (ht : 0 < t) :
    (P t ≤ (1-δ)*p → P ((2:ℝ)^(m+m)*t) ≤ (1-q)*P t) ∧
    ((1+δ)*p ≤ P t → (1+q)*P t ≤ P (t/2^(m+m))) := by
  let A : ℝ := 2^(m+m)
  have hA : 0 < A := by unfold A; positivity
  have hmid (s : ℝ) (hs' : 0 < s) (he : 0 < P (s*A))
      (hc : (1-q) * P s ≤ P (s*A)) :
      (1-δ)*p < P s ∧ P (s*A) < (1+δ)*p := by
    have hp : 0 < P s := by
      have hu := iterate_height_step hb hs hs' 0 (m+m) (Nat.zero_le _)
      simp only [Nat.sub_zero,pow_zero,mul_one] at hu
      by_contra! h
      have hz := le_antisymm h (hn s hs')
      rw [hz,mul_zero] at hu
      exact he.not_ge hu
    exact midpoint_control hb hs hs' hp hq hd hsmall hpos hbN hc htest
  constructor
  · intro hl
    rw [mul_comm _ t]
    by_contra! hx
    have he := lt_of_le_of_lt (mul_nonneg (by linarith : 0 ≤ 1-q) (hn t ht)) hx
    exact hl.not_gt (hmid t ht he hx.le).1
  · intro hu
    by_contra! hx
    have ht' : 0 < P t := lt_of_lt_of_le (mul_pos (by linarith) hpos) hu
    have hc : (1-q) * P (t/A) ≤ P t := by
      have hh := mul_le_mul_of_nonneg_left hx.le (show 0 ≤ 1-q by linarith)
      rw [← mul_assoc] at hh
      exact hh.trans (by nlinarith [mul_nonneg (sq_nonneg q) ht'.le])
    have he : t/A*A = t := div_mul_cancel₀ t hA.ne'
    have hh := (hmid (t/A) (div_pos ht hA) (by rw [he]; exact ht')
      (by rw [he]; exact hc)).2
    rw [he] at hh
    exact hu.not_gt hh

end P21481
