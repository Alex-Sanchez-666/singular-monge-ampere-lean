import P21481.PlaneSectionScale
namespace P21481

theorem plane_volume_arithmetic {a b c r M t X l V I : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (ht : 0 < t) (hl : 0 < l) (hv : 0 < V)
    (h1 : c*X ≤ l) (h2 : l ≤ X)
    (h3 : a*(Real.log t/8) ≤ I) (h4 : I ≤ b*(1+Real.log t))
    (h5 : r ≤ t/l*I/V) (h6 : t/l*I/V ≤ M) (h7 : 1 ≤ Real.log t) :
    a/(8*M)*t*Real.log t ≤ V*X ∧ V*X ≤ 2*b/(r*c)*t*Real.log t := by
  rw [le_div_iff₀ hv,div_mul_eq_mul_div,le_div_iff₀ hl] at h5
  rw [div_le_iff₀ hv,div_mul_eq_mul_div,div_le_iff₀ hl] at h6
  constructor
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 8*M)]
    linarith only [h6,mul_le_mul_of_nonneg_left h3 ht.le,
      mul_le_mul_of_nonneg_left h2 (mul_pos hM hv).le]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hr hc)]
  have hi : I ≤ b*(2*Real.log t) :=
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le)
  linarith only [h5,mul_le_mul_of_nonneg_left hi ht.le,
    mul_le_mul_of_nonneg_left h1 (mul_pos hr hv).le]
end P21481
