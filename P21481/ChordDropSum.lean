import P21481.CutMass
import P21481.EntireDual
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481

/-- A nonnegative sequence with interval superlevel sets can lose
at most its peak height in all its downward steps together. -/
theorem chord_drop_sum (f : ℕ → ℝ) {v : ℝ} (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ v)
    (hc : ∀ i j k, i < j → j < k → min (f i) (f k) ≤ f j) (n : ℕ) :
    (∑ i ∈ Finset.range n, ENNReal.ofReal (f i - f (i+1))) ≤ ENNReal.ofReal v := by
  have h (m : ℕ) :
      (∑ i ∈ Finset.range m, max (f i - f (i+1)) 0) + f m ≤ v := by
    induction m with
    | zero => simpa using hb 0
    | succ m ih =>
      rw [Finset.sum_range_succ]
      rcases le_total (f (m+1)) (f m) with he|he
      · rw [max_eq_left (sub_nonneg.mpr he)]
        linarith
      rcases he.eq_or_lt with he|he
      · rw [← he,sub_self,max_self]
        linarith
      have hz : (∑ i ∈ Finset.range m, max (f i - f (i+1)) 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him := Finset.mem_range.mp hi
        have hle : f i ≤ f m := by
          by_contra! hgt
          exact (lt_min hgt he).not_ge (hc i m (m+1) him (by omega))
        rw [max_eq_right (sub_nonpos.mpr (show f i ≤ f (i+1) from ?_))]
        rcases (show i+1 ≤ m from him).eq_or_lt with h|h
        · rwa [h]
        simpa only [min_eq_left hle] using hc i (i+1) m (by omega) h
      rw [hz,max_eq_right (sub_nonpos.mpr he.le)]
      linarith [hb (m+1)]
  have hh := ENNReal.ofReal_le_ofReal (show (∑ i ∈ Finset.range n,
    max (f i - f (i+1)) 0) ≤ v by linarith [h n,hn n])
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)] at hh
  exact le_trans (Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (le_max_left _ _))) hh

end P21481
