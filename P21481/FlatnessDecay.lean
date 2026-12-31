import P21481.ReplacementLemma
namespace P21481

theorem flatness_smallness {s ρ M ε δ : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hρ : 0 < ρ) (hm : 0 < M) (hδ : (M+1)*ρ ≤ δ)
    (he' : ε ≤ ρ^2) (hr : ε < s^2) :
    M*ε*s^3/(s^2)^2 + ε ≤ δ := by
  have h : ε ≤ ρ*s := by
    rcases le_total s ρ with hl|hl <;> nlinarith
  have h1 : M*ε*s^3/(s^2)^2 = M*ε/s := by field_simp
  rw [h1]
  have h2 : M*ε/s ≤ M*ρ := by
    rw [div_le_iff₀ hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left h hm.le
  linarith [mul_le_of_le_one_right hρ.le hs']

theorem flatness_decay {s q M C ε : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1/2) (hm : 1 ≤ M) (hc : 0 < C)
    (h1 : C*q ≤ 1/4) (h2 : 2*C ≤ M*q^3) (he : 0 ≤ ε) :
    C*ε*(s^2)^2 + C*(M*ε*s^3 + ε*(s^2)^2)*q^4 ≤ M*ε*(q*s)^3 ∧
    C*(M*ε*s^3 + ε*(s^2)^2)/s^2 ≤ 4*C*M*ε*(1-q)*s := by
  have h3 : ε*(s^2)^2 ≤ M*ε*s^3 := by
    linarith [mul_le_mul_of_nonneg_right (hs'.trans hm) (show 0 ≤ ε*s^3 by positivity)]
  have h4 : C*(M*ε*s^3 + ε*(s^2)^2) ≤ 2*C*M*ε*s^3 := by
    linarith [mul_le_mul_of_nonneg_left h3 hc.le]
  constructor
  · have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ M*ε*s^3*q^3 by positivity)
    have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ε*s^3 by positivity)
    linarith [mul_le_mul_of_nonneg_right h4 (pow_nonneg hq.le 4),
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ C*ε*s^3 by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hq' (show 0 ≤ C*M*ε*s^3 by positivity)]

end P21481
