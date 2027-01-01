import P21481.SlabMomentUpper
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem plane_packed_axis {d : ℕ} [NeZero d] {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    (k : Fin d) (D : E ≃ₗ[ℝ] E) (hD : ∀ x, D x = (p.l 0)⁻¹ • LinearMap.adjoint L.toLinearMap x)
    (i : ℕ) (hi : (i:ℝ)*p.l k ≤ p.l 0/2) :
    ball ((i:ℝ) • p.w k) (1/2) ⊆ D ⁻¹' ball (0:E) 1 := by
  intro x hx
  let A := LinearMap.adjoint L.toLinearMap
  have hp := p.pos 0
  have hb := axis_norm_le p.backward hp.le (fun j => by
    rw [abs_of_pos (p.pos j)]; exact p.order (Fin.zero_le j)) (x-(i:ℝ) • p.w k)
  have hs := mem_ball.mp hx
  rw [dist_eq_norm] at hs
  have hl := hb.trans_lt (mul_lt_mul_of_pos_left hs hp)
  rw [map_sub,map_smul,p.backward] at hl
  have hu := norm_sub_norm_le (A x) ((i:ℝ) • p.l k • p.v k)
  rw [norm_smul,norm_smul,p.v.norm_eq_one,Real.norm_of_nonneg (p.pos k).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (i:ℝ))] at hu
  rw [mem_preimage,mem_ball_zero_iff,hD,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_lt_iff₀ hp]
  unfold A at hu
  linarith
end P21481
