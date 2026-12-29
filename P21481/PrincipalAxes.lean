import P21481.VolumeFactor
import Mathlib.Analysis.InnerProductSpace.SingularValues
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem principal_axes (L : E ≃ₗ[ℝ] E) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    ∃ v w : OrthonormalBasis (Fin d) ℝ E, ∃ l : Fin d → ℝ, Antitone l ∧
      (∀ i, 0 < l i) ∧ (∀ i, l i = L.toLinearMap.singularValues i) ∧
      (∀ i, L (v i) = l i • w i) ∧ (∀ i, LinearMap.adjoint L.toLinearMap (w i) = l i • v i) := by
  let A := L.toLinearMap
  let l := fun i : Fin d => A.singularValues i
  let v := A.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  have hp (i : Fin d) : 0 < l i :=
    A.injective_iff_forall_lt_finrank_singularValues_pos.mp L.injective i (hd.symm ▸ i.isLt)
  have he (i : Fin d) : A.adjoint (A (v i)) = l i ^ 2 • v i := by
    unfold l
    rw [A.sq_singularValues_fin hd]
    simpa only [v,LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hd i
  let w := fun i => (l i)⁻¹ • A (v i)
  have hw (i : Fin d) : A.adjoint (w i) = l i • v i := by
    unfold w
    rw [map_smul,he,smul_smul,pow_two,← mul_assoc,inv_mul_cancel₀ (hp i).ne',one_mul]
  have hon : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(l i)⁻¹ • A (v i),w j⟫ = _
    rw [real_inner_smul_left,← LinearMap.adjoint_inner_right,hw,real_inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal]
    split_ifs with h
    · subst j
      rw [mul_one,inv_mul_cancel₀ (hp i).ne']
    · simp
  have hs := hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hd])
  refine ⟨v,OrthonormalBasis.mk hon hs.ge,l,fun i j hij => A.singularValues_antitone hij,
    hp,fun _ => rfl,?_,?_⟩
  · rw [OrthonormalBasis.coe_mk]
    intro i
    unfold w
    rw [smul_inv_smul₀ (hp i).ne']
    rfl
  rw [OrthonormalBasis.coe_mk]
  exact hw
end P21481
