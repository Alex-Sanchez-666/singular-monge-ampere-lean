import P21481.BlowupData
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

def shortSpace (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) : Submodule ℝ E where
  carrier := {x | ∀ i : Fin d, i.val < k → ⟪v i,x⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [inner_add_right,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro r x hx i hi
    rw [real_inner_smul_right,hx i hi,mul_zero]

theorem short_axis_mem (v : OrthonormalBasis (Fin d) ℝ E) {k : ℕ}
    {j : Fin d} (hj : k ≤ j.val) : v j ∈ shortSpace v k := by
  intro i hi
  rw [orthonormal_iff_ite.mp v.orthonormal]
  split_ifs with h
  · subst j
    omega
  · rfl

theorem long_correction (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (y : E)
    (h : ∀ i : Fin d, i.val < k → |⟪v i,y⟫| ≤ 1) :
    ∃ z : E, ‖z‖ ≤ d ∧ y-z ∈ shortSpace v k := by
  let f := fun i : Fin d => if i.val < k then ⟪v i,y⟫ else 0
  refine ⟨∑ i, f i • v i,?_,?_⟩
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,v.norm_eq_one,mul_one,Real.norm_eq_abs]
        unfold f
        split
        · exact h i ‹_›
        · simp
      _ = _ := by simp
  intro i hi
  rw [inner_sub_right,inner_sum]
  simp only [real_inner_smul_right,orthonormal_iff_ite.mp v.orthonormal,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [f,hi]
end P21481
