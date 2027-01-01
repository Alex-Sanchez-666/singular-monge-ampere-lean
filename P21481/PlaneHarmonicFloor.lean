import P21481.PlaneSectionScale
namespace P21481
theorem plane_harmonic_floor (n : ℕ) :
    Real.log ((n:ℝ)+1) ≤ ∑ i ∈ Finset.range n, ((i:ℝ)+1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+1)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),add_div ((n:ℝ)+1) 1,
      div_self (by positivity),one_div] at h
    linarith
end P21481
