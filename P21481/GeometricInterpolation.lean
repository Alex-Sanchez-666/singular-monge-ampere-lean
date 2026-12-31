import P21481.HeightIteration
namespace P21481

theorem geometric_interpolation {V : ℝ → ℝ} {A t C α : ℝ} (ha : 1 < A) (ht : 0 < t)
    (hc : 0 < C) (hp : 0 ≤ α) (hm : ∀ s ≥ t, ∀ r ≥ s, V s ≤ V r)
    (h : ∀ n : ℕ, V (A^n*t) ≤ C*(A^n*t)^α) :
    ∀ s ≥ t, V s ≤ C*A^α*s^α := by
  intro s hs
  have hs' := ht.trans_le hs
  have ha' := zero_lt_one.trans ha
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div ht).mpr hs) ha
  have hu : A^(n+1)*t ≤ A*s := by
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp hn) ha'.le
  refine (hm s hs _ ((div_lt_iff₀ ht).mp hn').le).trans ((h (n+1)).trans ?_)
  rw [mul_assoc C,← Real.mul_rpow ha'.le hs'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu hp) hc.le

end P21481
