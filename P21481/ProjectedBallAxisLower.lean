import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem projected_ball_axis_lower (p : PrincipalFrame L d) (k : Fin d)
    {K : Set E} {B r : ℝ} (hr : 0 ≤ r) (ho : L ⁻¹' K ⊆ closedBall 0 B)
    (hb : closedBall 0 r ⊆ (longPlane p.w k.val).orthogonalProjectionOnto '' K) :
    ∀ i < k, r ≤ B * p.l i := by
  intro i hi
  let W := longPlane p.w k.val
  have hw : p.w i ∈ W := ((shortSpace p.w k.val).mem_orthogonal' _).mpr
    (fun _ hx => hx i hi)
  let z : W := ⟨p.w i,hw⟩
  have hz : ‖z‖ = 1 := p.w.norm_eq_one i
  obtain ⟨x,hx,he⟩ := hb (show r • z ∈ closedBall (0:W) r by
    rw [mem_closedBall_zero_iff,norm_smul,hz,Real.norm_of_nonneg hr,mul_one])
  obtain ⟨y,rfl⟩ := L.surjective x
  have hy := mem_closedBall_zero_iff.mp (ho (show y ∈ L ⁻¹' K from hx))
  have h : ⟪L y,p.w i⟫ = r := by
    change ⟪L y,(z:E)⟫ = r
    rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_right z (L y)]
    change W.orthogonalProjectionOnto (L y) = r • z at he
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hz,one_pow,mul_one]
  change ⟪L.toLinearMap y,p.w i⟫ = r at h
  rw [← LinearMap.adjoint_inner_right,p.backward,real_inner_smul_right] at h
  rw [← h,mul_comm B]
  exact mul_le_mul_of_nonneg_left ((real_inner_le_norm y (p.v i)).trans
    (by rw [p.v.norm_eq_one,mul_one]; exact hy)) (p.pos i).le

end P21481
