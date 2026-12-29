import P21481.ShearEquiv
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem pole_map (hd : Module.finrank ℝ E = d) (hd' : 1 < d)
    (v : OrthonormalBasis (Fin d) ℝ E) {a : ℝ} (ha : 0 < a) :
    ∃ S : E ≃ₗ[ℝ] E, volumeFactor S = a^(d-1) ∧
      ∀ x, S x = a • x + (1-a) • (⟪v 0,x⟫ • v 0) := by
  let A := (innerSL ℝ (v 0)).toLinearMap.smulRight (v 0) - LinearMap.id
  have H (x : E) : A x = ⟪v 0,x⟫ • v 0 - x := rfl
  have hl : ∀ j : Fin d, j.val < 1 → A (v j) = 0 := by
    intro j hj
    have hz : j = 0 := Fin.ext (show j.val = 0 by omega)
    rw [hz,H,real_inner_self_eq_norm_sq,v.norm_eq_one,one_pow,one_smul,sub_self]
  have hs : ∀ i : Fin d, 1 ≤ i.val → ∀ x, ⟪v i,A x⟫ = -⟪v i,x⟫ := by
    intro i hi x
    have hn : i ≠ 0 := by intro he; subst i; simp at hi
    rw [H,inner_sub_right,real_inner_smul_right,orthonormal_iff_ite.mp v.orthonormal,
      ite_eq_right hn,mul_zero,zero_sub]
  obtain ⟨S,hS,h⟩ := shear_equivalence hd v hd' A hl hs one_pos ha
  refine ⟨S,by simpa using hS,?_⟩
  intro x
  rw [h,one_smul,H,smul_sub,sub_smul _ _ x,one_smul]
  abel
end P21481
