import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem fixed_slice_radius {d : ℕ} {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    (k : Fin d) (V : Submodule ℝ E)
    (hp : dist (longPlane p.w k.val).starProjection V.starProjection ≤ 1/2)
    {x : E} (hx : L x ∈ Vᗮ) : ‖L x‖ ≤ 2 * p.l k * ‖x‖ := by
  let W := longPlane p.w k.val
  have hz : V.starProjection (L x) = 0 :=
    congrArg V.subtype (V.orthogonalProjectionOnto_apply_of_mem_orthogonal hx)
  have h := (W.starProjection - V.starProjection).le_opNorm (L x)
  change ‖W.starProjection (L x) - V.starProjection (L x)‖ ≤ _ at h
  rw [hz,sub_zero,← dist_eq_norm] at h
  have hl := h.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have hu := norm_add_le (L x - W.starProjection (L x)) (W.starProjection (L x))
  rw [sub_add_cancel] at hu
  have hs : ‖L x - W.starProjection (L x)‖ ≤ p.l k * ‖x‖ := short_component_bound p k x
  linarith

end P21481
