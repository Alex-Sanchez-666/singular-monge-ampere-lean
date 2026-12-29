import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic estimates for the height-mass contradiction

These numerical lemmas support the telescoping form of the uniqueness
argument. They contain no geometric assumptions.
-/

open Filter Finset
open scoped Topology

namespace P21481

/-- A nonnegative sequence cannot lose a positive harmonic amount at
every sufficiently large index. -/
theorem harmonic_drop_contradiction {F : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ F n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) ≤ F n - F (n + 1)) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hs : Summable (fun n : ℕ => c / ((n + N : ℕ) : ℝ)) := by
    apply summable_of_sum_range_le (c := F N) (fun n => by positivity)
    intro n
    calc
      ∑ i ∈ range n, c / ((i + N : ℕ) : ℝ) ≤
          ∑ i ∈ range n, (F (i + N) - F ((i + 1) + N)) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hN (i + N) (by omega)
      _ = F N - F (n + N) := by
        simpa using Finset.sum_range_sub' (fun i => F (i + N)) n
      _ ≤ F N := sub_le_self _ (hf _)
  have hs' : Summable (fun n : ℕ => c * (1 / (n : ℝ))) := by
    simpa [div_eq_mul_inv] using (summable_nat_add_iff (f := fun n : ℕ => c / (n : ℝ)) N).mp hs
  exact Real.not_summable_one_div_natCast
    ((summable_mul_left_iff (ne_of_gt hc)).mp hs')

/-- At dyadic radius r, a sufficiently small multiple of r/n has
height-mass upper bound at most r/2. The coefficient is independent of n. -/
theorem exists_dyadic_height_bound {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let r := (1 / 2 : ℝ) ^ (n + 1)
      let t := c * r / (n : ℝ)
      0 < t ∧ t ≤ 1 ∧ C * t * Real.log (Real.exp 1 / t) ≤ r / 2 := by
  let c : ℝ := (8 * C)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hC)
  refine ⟨c, hc, ?_⟩
  have hev (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop a)
  filter_upwards [hev 1, hev c, hev (1 - Real.log c)] with n hn1 hnc hnlog
  let r := (1 / 2 : ℝ) ^ (n + 1)
  let t := c * r / (n : ℝ)
  change 0 < t ∧ t ≤ 1 ∧ C * t * Real.log (Real.exp 1 / t) ≤ r / 2
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hr : 0 < r := pow_pos (by norm_num) _
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht : 0 < t := div_pos (mul_pos hc hr) hn
  have ht1 : t ≤ 1 := by
    apply (div_le_one hn).mpr
    exact (mul_le_of_le_one_right hc.le hr1).trans hnc
  have hrlog : Real.log r = -((n : ℝ) + 1) * Real.log 2 := by
    dsimp [r]
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [Real.log_pow, hhalf]
    push_cast
    ring
  have hlogeq : Real.log (Real.exp 1 / t) =
      1 - Real.log c + ((n : ℝ) + 1) * Real.log 2 + Real.log (n : ℝ) := by
    rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt ht), Real.log_exp]
    dsimp [t]
    rw [Real.log_div (mul_ne_zero (ne_of_gt hc) (ne_of_gt hr)) (ne_of_gt hn),
      Real.log_mul (ne_of_gt hc) (ne_of_gt hr), hrlog]
    ring
  have hlogle : Real.log (Real.exp 1 / t) ≤ 4 * (n : ℝ) := by
    rw [hlogeq]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hprod := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ (n : ℝ) + 1)
    have hln := Real.log_le_self hn.le
    linarith
  refine ⟨ht, ht1, ?_⟩
  calc
    C * t * Real.log (Real.exp 1 / t) ≤ C * t * (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogle (mul_nonneg hC.le ht.le)
    _ = r / 2 := by
      dsimp [t, c]
      field_simp
      ring

end P21481
