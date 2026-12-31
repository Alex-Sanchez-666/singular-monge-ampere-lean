import P21481.RadialBounds
open Set Metric Filter Topology
namespace P21481

theorem flat_balance {d j : ℕ} (hj : 2*j < d) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ V : ℝ, 0 < V →
      let s := A * r ^ ((d:ℝ) / (d-2*j:ℕ))
      (2*r)^d * V * (s/a)^j < c * (V * a^j * s^(d-j)) := by
  let k := d-2*j
  have hk : 0 < k := by unfold k; omega
  let A := 1 + (2:ℝ)^d / (c*a^j*a^j)
  have hA : 1 < A := by unfold A; exact lt_add_of_pos_right _ (by positivity)
  have h1 : (2:ℝ)^d < c*a^j*a^j*A^k := by
    have hp : (2:ℝ)^d / (c*a^j*a^j) < A := by unfold A; linarith
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp
      (hp.trans_le (le_self_pow₀ hA.le hk.ne')))
  refine ⟨A,zero_lt_one.trans hA,?_⟩
  intro r hr V hV s
  have hs : 0 < s := by unfold s; have := zero_lt_one.trans hA; positivity
  have he : s^k = A^k * r^d := by
    change (A * r ^ ((d:ℝ) / k)) ^ k = _
    rw [mul_pow,← Real.rpow_mul_natCast hr.le,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  have hd : d-j = k+j := by unfold k; omega
  rw [hd,pow_add,he,div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < a^j)]
  convert mul_lt_mul_of_pos_right h1 (show 0 < r^d * V * s^j by positivity) using 1 <;> ring
end P21481
