import P21481.PolarFunctional
namespace P21481

theorem iterate_height_step {P : ℝ → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (hs : ∀ t > 0, P (t*2) ≤ b * P t) {t : ℝ} (ht : 0 < t)
    (j k : ℕ) (hjk : j ≤ k) :
    P (t * 2^k) ≤ b^(k-j) * P (t * 2^j) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.succ_sub hk,pow_succ b, pow_succ (2:ℝ), ← mul_assoc t,
      mul_comm (b ^ _),mul_assoc b]
    exact (hs _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem height_window_bounds {P : ℝ → ℝ} {b q : ℝ} (hb : 1 ≤ b)
    (hs : ∀ t > 0, P (t*2) ≤ b * P t) {t : ℝ} (ht : 0 < t)
    (hp : 0 < P t) (hq : q < 1) {N : ℕ} (hclose : (1-q) * P t ≤ P (t * 2^N))
    (j : ℕ) (hj : j ≤ N) :
    (1-q) * P t ≤ b^N * P (t * 2^j) ∧ P (t * 2^j) ≤ b^N * P t := by
  have hu := iterate_height_step hb hs ht 0 j (Nat.zero_le _)
  simp only [pow_zero,mul_one,Nat.sub_zero] at hu
  have hl := hclose.trans (iterate_height_step hb hs ht j N hj)
  refine ⟨?_,hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hj) hp.le)⟩
  by_cases hjp : 0 ≤ P (t * 2^j)
  · exact hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.sub_le _ _)) hjp)
  · have hb' : 0 < b := by linarith
    exact False.elim ((not_lt_of_ge (le_trans (mul_nonneg (by linarith) hp.le) hl))
      (mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hjp)))

end P21481
