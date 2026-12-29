import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Final scale comparisons in lem:compression and lem:long.
The estimates have been cleared of positive denominators.
-/
namespace P21481

/-- With the geometric constants fixed before the choice of λ,
one sufficiently small scale excludes too many long axes. -/
theorem compression_count {d k n : ℕ} (hd : 1 ≤ d) (hkn : k+n=d)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ l : ℝ, 0 < l → l < 1 → a * l^(2*n) ≤ l^(d-1)) :
    2*k ≤ d+1 := by
  by_contra hbad
  have he : 2*n+1 ≤ d-1 := by omega
  let l := min a 1 / 2
  have hl : 0 < l := half_pos (lt_min ha zero_lt_one)
  have hla : l < a := (half_lt_self (lt_min ha zero_lt_one)).trans_le (min_le_left _ _)
  have hl1 : l < 1 := (half_lt_self (lt_min ha zero_lt_one)).trans_le (min_le_right _ _)
  have hp := pow_le_pow_of_le_one hl.le hl1.le he
  have hs := (h l hl hl1).trans hp
  rw [pow_succ, mul_comm a] at hs
  exact (not_le.mpr hla) (le_of_mul_le_mul_left hs (pow_pos hl _))

/-- Substitute v = s^(d+1) into the cap and strip powers.
Their comparison reads s^(d+1) ≤ C s^(2(k-1)). -/
theorem long_count {d k : ℕ} (hk : 1 ≤ k) {C s₀ : ℝ}
    (h : ∀ s : ℝ, s₀ ≤ s → 1 ≤ s → s^(d+1) ≤ C * s^(2*(k-1))) :
    d+3 ≤ 2*k := by
  by_contra hbad
  have he : 2*(k-1)+1 ≤ d+1 := by omega
  let s := max (max C s₀) 1 + 1
  have hs : 1 ≤ s := by unfold s; linarith [le_max_right (max C s₀) (1:ℝ)]
  have hC : C < s := by
    unfold s
    linarith [(le_max_left C s₀).trans (le_max_left (max C s₀) 1)]
  have hs₀ : s₀ ≤ s := by
    unfold s
    linarith [(le_max_right C s₀).trans (le_max_left (max C s₀) 1)]
  have hp := (pow_le_pow_right₀ hs he).trans (h s hs₀ hs)
  rw [pow_succ, mul_comm C] at hp
  exact (not_le.mpr hC) (le_of_mul_le_mul_left hp (pow_pos (zero_lt_one.trans_le hs) _))

/-- Convert the actual cap-versus-strip inequality with real exponents
to the count inequality, retaining the scale threshold. -/
theorem long_count_rpow {d k : ℕ} (hk : 1 ≤ k) {C v₀ : ℝ}
    (h : ∀ v : ℝ, v₀ ≤ v → 1 ≤ v →
      v ≤ C * v ^ ((2*(k-1) : ℕ) / ((d:ℝ)+1))) :
    d+3 ≤ 2*k := by
  apply long_count (C := C) (s₀ := v₀) hk
  intro s hs₀ hs
  have hs' : s ≤ s^(d+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hs (Nat.succ_pos d)
  have hv := h _ (hs₀.trans hs') (hs.trans hs')
  have hp : 0 < s := zero_lt_one.trans_le hs
  have he : ((↑(d+1 : ℕ) : ℝ) * ((↑(2*(k-1) : ℕ) : ℝ) / ((d:ℝ)+1))) =
      (↑(2*(k-1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
  rw [← Real.rpow_natCast_mul hp.le, he, Real.rpow_natCast] at hv
  exact hv

/-- The two scale estimates cannot hold for the same split into long and short axes. -/
theorem incompatible_axis_bounds {d k n : ℕ} (hk : 1 ≤ k) (hkn : k+n=d)
    {a C v₀ : ℝ} (ha : 0 < a)
    (small : ∀ l : ℝ, 0 < l → l < 1 → a * l^(2*n) ≤ l^(d-1))
    (large : ∀ v : ℝ, v₀ ≤ v → 1 ≤ v →
      v ≤ C * v ^ ((2*(k-1) : ℕ) / ((d:ℝ)+1))) : False := by
  have upper := compression_count (k := k) (by omega) hkn ha small
  have lower := long_count_rpow (d := d) hk large
  omega

/-- The last displayed bound of the long-axis argument, before clearing powers. -/
theorem cap_strip_count {d k : ℕ} (hk : 1 ≤ k) {C v₀ : ℝ}
    (h : ∀ v : ℝ, v₀ ≤ v → 1 ≤ v →
      v ^ ((1:ℝ) - 2 * ((k-1 : ℕ) : ℝ) * (1 / ((d:ℝ)+1))) ≤ C) :
    d+3 ≤ 2*k := by
  apply long_count_rpow (d := d) (C := C) (v₀ := v₀) hk
  intro v hv₀ hv
  have hv' := zero_lt_one.trans_le hv
  have H := h v hv₀ hv
  rw [Real.rpow_sub hv', Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hv' _)] at H
  rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_one_div _ ((d:ℝ)+1)]
  exact H

end P21481
