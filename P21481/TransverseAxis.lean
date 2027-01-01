import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem transverse_axis (p : PrincipalFrame L d) (k : Fin d) (W : Submodule ℝ E)
    (hw : Module.finrank ℝ W = k.val) :
    ∃ x : E, ‖x‖ = 1 ∧ W.starProjection (L x) = 0 ∧ p.l k ≤ ‖L x‖ := by
  let A := W.orthogonalProjectionOnto.toLinearMap.comp L.toLinearMap
  let B : E →ₗ[ℝ] (Fin (d-k.val-1) → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (p.v ⟨k.val+1+i.val,by omega⟩)).toLinearMap
  have hd : Module.finrank ℝ E = d := by simpa using Module.finrank_eq_card_basis p.v.toBasis
  have hk : LinearMap.ker (A.prod B) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,hd,hw]
    omega
  obtain ⟨y,hy,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let x := ‖y‖⁻¹ • y
  have hx : ‖x‖ = 1 := norm_smul_inv_norm hne
  have he := LinearMap.mem_ker.mp ((LinearMap.ker (A.prod B)).smul_mem ‖y‖⁻¹ hy)
  refine ⟨x,hx,congrArg W.subtype (congrArg Prod.fst he),?_⟩
  have hl : p.l k * ‖x‖ ≤ ‖L.toLinearMap x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [axis_norm_sq (v:=p.v) (w:=p.w) (l:=p.l) p.forward,mul_pow,
      ← p.v.sum_sq_inner_right,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt i k with hi|hi
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p.pos k).le (p.order hi) 2) (sq_nonneg _)
    let t : Fin (d-k.val-1) := ⟨i.val-k.val-1,by omega⟩
    have ht := congrFun (congrArg Prod.snd he) t
    change ⟪p.v ⟨k.val+1+t.val,by omega⟩,x⟫ = 0 at ht
    rw [show (⟨k.val+1+t.val,by omega⟩ : Fin d) = i by ext; dsimp [t]; omega] at ht
    simp [ht]
  rw [hx,mul_one] at hl
  exact hl

end P21481
