import P21481.ReplacementLemma
open Filter Topology
namespace P21481

theorem flatness_stopping {q ε : ℝ} (hq : 0 < q) (hq' : q < 1) (he : 0 < ε)
    (P : ℝ → Prop) (h0 : P (1/2))
    (step : ∀ s > (0:ℝ), s ≤ 1/2 → ε < s^2 → P s → P (q*s)) :
    ∃ s > (0:ℝ), s ≤ 1/2 ∧ s^2 ≤ ε ∧ P s := by
  by_contra! h
  have hi (n : ℕ) : P (q^n * (1/2)) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 : 0 < q^n * (1/2) := by positivity
      have h2 : q^n * (1/2) ≤ 1/2 :=
        mul_le_of_le_one_left (by norm_num) (pow_le_one₀ hq.le hq'.le)
      rw [pow_succ',mul_assoc]
      exact step _ h1 h2 (lt_of_not_ge fun he' => h _ h1 h2 he' ih) ih
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (1/2:ℝ)).pow 2
  obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds (by simpa using he :
    (0 * (1/2:ℝ))^2 < ε))).exists
  exact h _ (by positivity : 0 < q^n * (1/2)) (mul_le_of_le_one_left (by norm_num)
    (pow_le_one₀ hq.le hq'.le)) hn.le (hi n)

end P21481
