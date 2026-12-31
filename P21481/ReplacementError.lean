import P21481.Restriction
namespace P21481

theorem replacement_error {ε u v B : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (hb : 0 ≤ B) (hu : -B ≤ u)
    (hl : (1+ε)*v ≤ u) (hh : u ≤ (1-ε)*v) :
    |u-v| ≤ 2*ε*B := by
  have hv : -2*B ≤ v := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-ε by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hs hb]
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv he]

theorem replacement_scale_bounds {ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    {d : ℕ} (hd : 0 < d) : (1-ε)^d ≤ 1-ε ∧ 1+ε ≤ (1+ε)^d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ,pow_succ]
  exact ⟨mul_le_of_le_one_left (by linarith) (pow_le_one₀ (by linarith) (by linarith)),
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))⟩

end P21481
