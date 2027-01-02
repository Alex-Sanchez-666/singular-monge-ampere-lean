import P21481.SectionStep
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Filter Topology
namespace P21481
variable {F : Type*} [NormedAddCommGroup F] {u : ℕ → F} {e : ℕ → ℝ}

theorem section_relative_growth (hd : ∀ i, ‖u i - u (i+1)‖ ≤ e i * ‖u i‖)
    (i : ℕ) : ‖u i‖ ≤ Real.exp (∑ j ∈ Finset.range i, |e j|) * ‖u 0‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,add_comm _ |e i|,Real.exp_add,mul_assoc]
    have h := (Real.add_one_le_exp |e i|)
    calc
      _ ≤ ‖u i - u (i+1)‖ + ‖u i‖ := by
        have h1 := norm_sub_le (u i - u (i+1)) (u i)
        rwa [show u i - u (i+1) - u i = -u (i+1) by abel,norm_neg] at h1
      _ ≤ (|e i| + 1) * ‖u i‖ := by
        rw [add_mul,one_mul]
        exact add_le_add ((hd i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) le_rfl
      _ ≤ _ := mul_le_mul h ih (norm_nonneg _) (Real.exp_pos _).le

theorem section_relative_convergence [CompleteSpace F] (hs : Summable e)
    (hd : ∀ i, ‖u i - u (i+1)‖ ≤ e i * ‖u i‖) :
    ∃ P : F, Tendsto u atTop (𝓝 P) ∧ ∀ n,
      dist (u n) P ≤ ∑' j, |e (n+j)| * (Real.exp (∑' i, |e i|) * ‖u 0‖) := by
  let K := Real.exp (∑' i, |e i|) * ‖u 0‖
  have hb (i : ℕ) : ‖u i‖ ≤ K :=
    (section_relative_growth hd i).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hs.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _))) (norm_nonneg _))
  have h (i : ℕ) : dist (u i) (u i.succ) ≤ |e i| * K := by
    rw [dist_eq_norm]
    exact (hd i).trans (mul_le_mul (le_abs_self _) (hb i) (norm_nonneg _) (abs_nonneg _))
  have hsum := hs.abs.mul_right K
  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ h hsum)
  exact ⟨P,hP,dist_le_tsum_of_dist_le_of_tendsto _ h hsum hP⟩
end P21481
