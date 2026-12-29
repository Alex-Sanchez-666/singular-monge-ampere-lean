import P21481.SphereLower
open scoped RealInnerProductSpace
namespace P21481

theorem invert_slope_powers {a b c C : ℝ} {d : ℕ} (hd : d ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 < C)
    (h : c*a^(1/(d:ℝ)) ≤ b ∧ b ≤ C*a^(1/(d:ℝ))) :
    (C^d)⁻¹*b^d ≤ a ∧ a ≤ (c^d)⁻¹*b^d := by
  obtain ⟨h1,h2⟩ := h
  have h₁ := pow_le_pow_left₀ (by positivity) h1 d
  have h₂ := pow_le_pow_left₀ hb h2 d
  rw [mul_pow,one_div,Real.rpow_inv_natCast_pow ha hd] at h₁ h₂
  rw [inv_mul_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
  exact ⟨h₂,h₁⟩
end P21481
