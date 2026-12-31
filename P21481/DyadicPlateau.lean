import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481

theorem dyadic_plateau {P : ℝ → ℝ} (hP : AntitoneOn P (Ioi 0))
    (hd : ∀ n : ℤ, P (2 ^ n) = P 1) {v : ℝ} (hv : 0 < v) : P v = P 1 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt v (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt v⁻¹ (show (1:ℝ) < 2 by norm_num)
  have hlo : (2:ℝ) ^ (-(k:ℤ)) ≤ v := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_lt_comm₀ (by positivity) hv).mpr hk |>.le
  have hhi : v ≤ (2:ℝ) ^ (n:ℤ) := by simpa using hn.le
  exact le_antisymm ((hP (show (0:ℝ) < 2 ^ (-(k:ℤ)) by positivity) hv hlo).trans_eq
    (hd _)) ((hd (n:ℤ)).symm.trans_le (hP hv (show (0:ℝ) < 2 ^ (n:ℤ) by positivity) hhi))

end P21481
