import P21481.NarrowWindow
import P21481.MidpointIndex
namespace P21481

theorem midpoint_control {P : ℝ → ℝ} {b q p δ : ℝ} (hb : 1 ≤ b)
    (hs : ∀ t > 0, P (t*2) ≤ b * P t) {t : ℝ} (ht : 0 < t)
    (hp : 0 < P t) (hq : 0 < q) (hd : δ < 1/2) (hsmall : 10*q ≤ δ)
    (hpos : 0 < p) {m : ℕ} (hbN : b^(m+m) ≤ 1+q)
    (hc : (1-q) * P t ≤ P (t * 2^(m+m)))
    (htest : ∀ s > 0, (∀ n : ℤ, n.natAbs ≤ m → |P (s * 2^n) / P s - 1| ≤ 6*q) →
      |P s - p| < δ/2*p) :
    (1-δ)*p < P t ∧ P (t * 2^(m+m)) < (1+δ)*p := by
  have hsm : q ≤ 1/4 := by linarith
  have h := narrow_window hb hs ht hp hq hsm hbN hc
  have hm := h m (by omega)
  have hm' := htest (t * 2^m) (by positivity) (fun n hn => by
    obtain ⟨j,hj,he⟩ := midpoint_index m n hn
    rw [mul_assoc,he]
    exact narrow_ratio hp hq hsm (h j hj) hm)
  obtain ⟨hl,hu⟩ := abs_lt.mp hm'
  constructor
  · by_contra! hx
    have ha := hm.2.trans (mul_le_mul_of_nonneg_left hx (by linarith))
    rw [← mul_assoc] at ha
    have hh : (1+q)*(1-δ) ≤ 1-δ/2 := by nlinarith
    linarith [ha.trans (mul_le_mul_of_nonneg_right hh hpos.le)]
  · by_contra! hx
    have ha := hx.trans (h (m+m) le_rfl).2
    have hh : (1+q)*(1+δ/2) ≤ (1-2*q)*(1+δ) := by nlinarith [mul_lt_mul_of_pos_left hd hq]
    have hc' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-2*q by linarith)
    have he := mul_le_mul_of_nonneg_left hm.1 (show 0 ≤ 1+q by linarith)
    have hl' := mul_le_mul_of_nonneg_right hh hpos.le
    have hu' := mul_lt_mul_of_pos_left hu (show 0 < 1+q by linarith)
    linarith

end P21481
