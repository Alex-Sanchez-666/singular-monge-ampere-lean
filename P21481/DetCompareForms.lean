import P21481.PositiveRankDecomposition
import P21481.DetRankIncrease
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

theorem det_monotone_form (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪A v,v⟫) (hle : ∀ v, ⟪A v,v⟫ ≤ ⟪B v,v⟫) :
    |A.det| ≤ |B.det| := by
  have hs : (B-A).IsSymmetric := by
    intro v w
    rw [LinearMap.sub_apply,LinearMap.sub_apply,inner_sub_left,inner_sub_right,hb v w,ha v w]
  have hn (v : E) : 0 ≤ ⟪(B-A) v,v⟫ := by
    rw [LinearMap.sub_apply,inner_sub_left]
    exact sub_nonneg.mpr (hle v)
  obtain ⟨f,x,hx,hf⟩ := positive_rank_decomposition hs hn
  have hh := det_rank_sum_increase Finset.univ hp f x hf
  rwa [← hx,add_comm,sub_add_cancel] at hh

theorem det_compare_forms {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hp : ∀ v, v ≠ 0 → 0 < ⟪A v,v⟫)
    (h : ∀ v, c*⟪A v,v⟫ ≤ ⟪B v,v⟫ ∧ ⟪B v,v⟫ ≤ C*⟪A v,v⟫) :
    c^(Module.finrank ℝ E)* |A.det| ≤ |B.det| ∧
    |B.det| ≤ C^(Module.finrank ℝ E)* |A.det| := by
  have hs (r : ℝ) : (r • A).IsSymmetric := by
    intro v w
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,ha v w]
  have ht (r : ℝ) (hr : 0 < r) :
      |(r • A).det| = r^(Module.finrank ℝ E)* |A.det| := by
    rw [LinearMap.det_smul,abs_mul,abs_pow,abs_of_pos hr]
  rw [← ht c hc,← ht C hC]
  constructor
  · apply det_monotone_form (hs c) hb
    · intro v hv
      rw [LinearMap.smul_apply,real_inner_smul_left]
      exact mul_pos hc (hp v hv)
    intro v
    rw [LinearMap.smul_apply,real_inner_smul_left]
    exact (h v).1
  apply det_monotone_form hb (hs C) (fun v hv => (mul_pos hc (hp v hv)).trans_le (h v).1)
  intro v
  rw [LinearMap.smul_apply,real_inner_smul_left]
  exact (h v).2
end P21481
