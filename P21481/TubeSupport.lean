import P21481.BlowupLimits
import P21481.AxisNorm
import P21481.Sections
open Set Metric Filter Topology
open scoped RealInnerProductSpace
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

theorem tube_support (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ)
    {A B h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ B)
    (hs : ∀ i : Fin d, k ≤ i.val → |⟪b i,x⟫| ≤ h)
    (hl : ∀ i : Fin d, i.val < k → |⟪b i,y⟫| ≤ A) :
    |⟪x,y⟫| ≤ d * (A + h*B) := by
  have he := congrArg (fun z => ⟪z,y⟫) (b.sum_repr' x)
  change ⟪∑ i, ⟪b i,x⟫ • b i,y⟫ = ⟪x,y⟫ at he
  rw [← he,sum_inner]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, (A + h*B) := by
      apply Finset.sum_le_sum
      intro i _
      rw [real_inner_smul_left,abs_mul]
      by_cases hi : i.val < k
      · have ht : |⟪b i,x⟫| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans (by rw [b.norm_eq_one,one_mul]; exact hx)
        exact (mul_le_mul ht (hl i hi) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact le_add_of_nonneg_right (mul_nonneg hh hB))
      · have ht : |⟪b i,y⟫| ≤ B :=
          (abs_real_inner_le_norm _ _).trans (by rw [b.norm_eq_one,one_mul]; exact hy)
        exact (mul_le_mul (hs i (le_of_not_gt hi)) ht (abs_nonneg _) hh).trans
          (le_add_of_nonneg_left hA)
    _ = _ := by simp [mul_add]
end P21481
