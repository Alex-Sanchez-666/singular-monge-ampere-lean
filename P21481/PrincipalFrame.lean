import P21481.AxisProduct
import P21481.PrincipalAxes
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Principal frames of an ellipsoid. The left frame lives in the original
coordinates and the right frame in the normalized coordinates. -/
structure PrincipalFrame (L : E ≃ₗ[ℝ] E) (d : ℕ) where
  v : OrthonormalBasis (Fin d) ℝ E
  w : OrthonormalBasis (Fin d) ℝ E
  l : Fin d → ℝ
  order : Antitone l
  pos : ∀ i, 0 < l i
  forward : ∀ i, L (v i) = l i • w i
  backward : ∀ i, LinearMap.adjoint L.toLinearMap (w i) = l i • v i
  product : volumeFactor L = ∏ i, l i

theorem principal_frame_exists (L : E ≃ₗ[ℝ] E) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    Nonempty (PrincipalFrame L d) := by
  obtain ⟨v,w,l,hm,hp,he,hf,hb⟩ := principal_axes L hd
  refine ⟨⟨v,w,l,hm,hp,hf,hb,?_⟩⟩
  rw [axis_product L hd]
  exact Finset.prod_congr rfl fun i _ => (he i).symm

variable {L : E ≃ₗ[ℝ] E} {d : ℕ} (p : PrincipalFrame L d)

theorem axis_inverse (i : Fin d) : L.symm (p.w i) = (p.l i)⁻¹ • p.v i := by
  apply L.injective
  rw [L.apply_symm_apply,map_smul,p.forward,inv_smul_smul₀ (p.pos i).ne']

theorem axis_rank {T : E ≃ₗ[ℝ] E} {t : ℝ}
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) (i : Fin d) :
    T (p.v i) = (t / p.l i) • p.w i := by
  apply ext_inner_left ℝ
  intro z
  obtain ⟨y,rfl⟩ := L.surjective z
  rw [hpair,real_inner_smul_right]
  change _ = _ * ⟪L.toLinearMap y,p.w i⟫
  rw [← LinearMap.adjoint_inner_right,p.backward,real_inner_smul_right,← mul_assoc,
    div_mul_cancel₀ _ (p.pos i).ne']
end P21481
