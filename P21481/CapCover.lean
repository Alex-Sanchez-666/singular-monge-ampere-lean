import P21481.CapPatch
import P21481.TailSmall
open Set Metric MeasureTheory Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d k : ℕ}

theorem cap_cover (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (e : E)
    {r a : ℝ} (hr : d*(2*r) ≤ 1/2) (ha : 0 < a) (T : E ≃ₗ[ℝ] E) :
    T '' ball (0:E) 1 ⊆ ((2/3:ℝ) • (T '' ball (0:E) 1) ∪
      T '' shortTail v k (a/2)) ∪ ⋃ j, T '' capPatch v k e r a j := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball,dist_zero_right] at hx
  rcases lt_or_ge ‖x‖ (2/3) with h|h
  · left; left
    apply mem_smul_set.mpr
    refine ⟨T ((2/3:ℝ)⁻¹ • x),⟨_,?_,rfl⟩,?_⟩
    · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num),
        inv_mul_lt_iff₀ (by norm_num : (0:ℝ)<2/3),mul_one]
      exact h
    rw [← map_smul,smul_inv_smul₀ (by norm_num : (2/3:ℝ) ≠ 0)]
  by_cases hs : ∃ i : Fin d, k ≤ i.val ∧ a/2 < |⟪v i,x⟫|
  · exact Or.inl (Or.inr ⟨x,⟨hx,hs⟩,rfl⟩)
  push Not at hs
  obtain ⟨i,j,l,H⟩ := capForm_cover v e (show 1/2 < ‖x‖ by linarith) hr
  right
  exact mem_iUnion.mpr ⟨(i,j,l),x,⟨hx,H,fun m hm => (hs m hm).trans_lt (half_lt_self ha)⟩,rfl⟩
end P21481
