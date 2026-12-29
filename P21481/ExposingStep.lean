import P21481.PatchPacking
open Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exposing_step {e a p : E} {N : ℕ} (hN : 0 < (N:ℝ))
    (hp : ⟪p,a-e⟫ < 0) :
    ∃ η > 0, ∀ H > (0:ℝ), ∃ v : E, ⟪v,a-e⟫ = H ∧
      ∀ z : E, ⟪p,z-e⟫ < η → -(N:ℝ)*⟪v,z-e⟫ ≤ H/4 := by
  let g := -⟪p,a-e⟫
  have hg : 0 < g := neg_pos.mpr hp
  refine ⟨g / (4*(N:ℝ)),by positivity,?_⟩
  intro H hH
  refine ⟨(-(H/g)) • p,?_,?_⟩
  · rw [real_inner_smul_left,show ⟪p,a-e⟫ = -g by simp [g]]
    field_simp
  intro z hz
  rw [real_inner_smul_left]
  have h := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 4*(N:ℝ))).mp hz) hH
  field_simp
  linarith [(lt_div_iff₀ (by positivity : 0 < 4*(N:ℝ))).mp hz]
end P21481
