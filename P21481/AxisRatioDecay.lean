import P21481.LossExponent
namespace P21481

theorem axis_ratio_decay {ρ : ℝ → ℝ} {H t η D : ℝ}
    (hh : 1 < H) (ht : 0 < t) (he : 0 < η) (hd : 0 < D)
    (h : ρ t ≤ η)
    (step : ∀ s ≥ t, ρ s ≤ η → ρ (H*s) ≤ ρ s / 2)
    (between : ∀ s ≥ t, ρ s ≤ η → ∀ r ∈ Set.Icc s (H*s), ρ r ≤ D * ρ s) :
    ∃ ν > (0:ℝ), ∃ C > (0:ℝ), ∀ r ≥ t, ρ r ≤ C * r^(-ν) := by
  have hp := zero_lt_one.trans hh
  obtain ⟨ν,hν,hl⟩ : ∃ ν > (0:ℝ), (1/2:ℝ) * H^ν ≤ 1 := by
    obtain ⟨h1,_,h2⟩ := loss_exponent hh (by norm_num : (0:ℝ) < 1/2) (by norm_num) one_pos
    exact ⟨_,h1,h2⟩
  have ht' (n : ℕ) : t ≤ H^n*t :=
    le_mul_of_one_le_left ht.le (one_le_pow₀ hh.le)
  have hη (n : ℕ) : (1/2:ℝ)^n * η ≤ η :=
    mul_le_of_le_one_left he.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hi (n : ℕ) : ρ (H^n*t) ≤ (1/2:ℝ)^n * η := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hx := step _ (ht' n) (ih.trans (hη n))
      rw [pow_succ' H,mul_assoc,pow_succ' (1/2:ℝ)]
      linarith
  refine ⟨ν,hν,D*η*(H*t)^ν,by positivity,?_⟩
  intro r hr
  have hr' := ht.trans_le hr
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near ((one_le_div ht).mpr hr) hh
  have hub := (div_lt_iff₀ ht).mp hu
  have hm := between _ (ht' n) ((hi n).trans (hη n)) r
    ⟨(le_div_iff₀ ht).mp hn,by simpa only [pow_succ',mul_assoc] using hub.le⟩
  refine (hm.trans (mul_le_mul_of_nonneg_left (hi n) hd.le)).trans ?_
  rw [Real.rpow_neg hr'.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le hub.le hν.le) (by positivity)).trans ?_
  rw [pow_succ,mul_assoc (H^n),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hp.le, mul_comm (n:ℝ) ν, Real.rpow_mul_natCast hp.le]
  have hz := pow_le_one₀ (by positivity : 0 ≤ (1/2:ℝ)*H^ν) hl (n:=n)
  rw [mul_pow] at hz
  calc
    _ = ((1/2:ℝ)^n * (H^ν)^n) * (D*η*(H*t)^ν) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hz

end P21481
