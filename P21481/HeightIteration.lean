import P21481.PropagateWindow
open Filter Topology
namespace P21481

theorem reverse_growth_impossible {P : ℝ → ℝ} {A b H C : ℝ}
    (hA : 0 < A) (hb : 1 < b) (hH : 0 < H)
    (hu : ∀ s > 0, P s ≤ C)
    (hs : ∀ s > 0, H ≤ P s → b*P s ≤ P (s/A)) (t : ℝ) (ht : 0 < t) :
    P t < H := by
  by_contra! h
  have hi (n : ℕ) : b^n * H ≤ P (t/A^n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hh : H ≤ P (t/A^n) := le_trans (le_mul_of_one_le_left hH.le
        (one_le_pow₀ hb.le)) ih
      rw [pow_succ' b,pow_succ A,← div_div, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih (by linarith)) (hs _ (by positivity) hh)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/H) hb
  exact ((div_lt_iff₀ hH).mp hn).not_ge ((hi n).trans (hu _ (by positivity)))

theorem forward_height_decay {P : ℝ → ℝ} {A b H : ℝ}
    (hA : 0 < A) (hb : 0 ≤ b) (hb' : b ≤ 1) (hH : 0 ≤ H)
    (hs : ∀ s > 0, P s ≤ H → P (A*s) ≤ b*P s) {t : ℝ} (ht : 0 < t)
    (h : P t ≤ H) (n : ℕ) : P (A^n*t) ≤ b^n * H := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hh : P (A^n*t) ≤ H := ih.trans (mul_le_of_le_one_left hH (pow_le_one₀ hb hb'))
    rw [pow_succ' b,pow_succ' A,mul_assoc,mul_assoc]
    exact le_trans (hs _ (by positivity) hh) (mul_le_mul_of_nonneg_left ih hb)

theorem forward_decay_impossible {P : ℝ → ℝ} {A b H c : ℝ}
    (hA : 0 < A) (hb : 0 ≤ b) (hb' : b < 1) (hH : 0 ≤ H)
    (hc : 0 < c) (hl : ∀ s > 0, c ≤ P s)
    (hs : ∀ s > 0, P s ≤ H → P (A*s) ≤ b*P s) (t : ℝ) (ht : 0 < t) :
    H < P t := by
  by_contra! h
  have he : Tendsto (fun n : ℕ => b^n * H) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const H
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hc)).exists
  change b^n * H < c at hn
  exact hn.not_ge ((hl _ (by positivity : 0 < A^n*t)).trans
    (forward_height_decay hA hb hb'.le hH hs ht h n))

end P21481
