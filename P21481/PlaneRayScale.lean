import P21481.PlaneSlopeMoment
open Filter Topology
namespace P21481

theorem plane_ray_scale {q : ℝ → ℝ}
    (hm : Monotone q) {P : ℝ} (hp : 0 < P) (hq : 0 ≤ q P)
    (hd : ∀ x ≥ P, q (4*x) ≤ 8*q x) (p : ℝ) :
    q p ≤ 8*q P*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by
  classical
  have h : ∃ n : ℕ, |p| ≤ (4:ℝ)^n*P := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|p|/P) (by norm_num : (1:ℝ) < 4)
    exact ⟨n,((div_lt_iff₀ hp).mp hn).le⟩
  let n := Nat.find h
  let t := (P+|p|)/P
  have ht : 1 ≤ t := (one_le_div hp).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have hn : (4:ℝ)^n ≤ 4*t := by
    by_cases hz : n = 0
    · rw [hz,pow_zero]; linarith
    have hl := lt_of_not_ge (Nat.find_min h (show n-1 < n by omega))
    have hb : (4:ℝ)^(n-1) ≤ t := (le_div_iff₀ hp).mpr (by linarith)
    rw [show (4:ℝ)^n = 4^(n-1)*4 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    linarith
  have hi (k : ℕ) : q (4^k*P) ≤ 8^k*q P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
      exact (hd _ (le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num)))).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht' := zero_lt_one.trans_le ht
  have he : (8:ℝ)^n ≤ 8*t*Real.sqrt t := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt ht'.le,← pow_mul,Nat.mul_comm,pow_mul,
      show (8:ℝ)^2 = 4^3 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hn 3).trans_eq (by ring)
  exact ((hm ((le_abs_self p).trans (Nat.find_spec h))).trans (hi n)).trans
    ((mul_le_mul_of_nonneg_right he hq).trans_eq (by unfold t; ring))
end P21481
