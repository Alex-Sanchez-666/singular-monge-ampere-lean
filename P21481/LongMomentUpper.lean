import P21481.LongProjectionBound
import P21481.LongPlaneRank
import P21481.OrthogonalCylinderMass
import P21481.RotateInput
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

theorem rotated_long_bound (v : OrthonormalBasis (Fin d) ℝ E)
    {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d) (k : Fin d)
    {m : ℝ} (hm : 0 < m) (hl : ∀ i < k, m ≤ p.l i) (x : E) :
    m * ‖(longPlane v k.val).starProjection x‖ ≤
      ‖LinearMap.adjoint L.toLinearMap (v.equiv p.w (Equiv.refl _) x)‖ := by
  let R := v.equiv p.w (Equiv.refl _)
  have h (i : Fin d) : ⟪p.w i,R x⟫ = ⟪v i,x⟫ := by
    rw [← show R (v i) = p.w i by simp [R],R.inner_map_map]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [axis_norm_sq (v:=p.w) (w:=p.v) (l:=p.l) p.backward,mul_pow,
    ← v.sum_sq_inner_right,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases lt_or_ge i k with hi|hi
  · have hs := (shortSpace v k.val).starProjection_apply_mem x
    rw [longPlane,Submodule.starProjection_orthogonal_val,inner_sub_right,hs i hi,sub_zero,
      h i,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hl i hi) 2) (sq_nonneg _)
  have hz := Submodule.inner_right_of_mem_orthogonal (short_axis_mem v hi)
    ((longPlane v k.val).starProjection_apply_mem x)
  rw [hz]
  simp [sq_nonneg]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem long_moment_upper (v : OrthonormalBasis (Fin d) ℝ E) (k : Fin d) (hk : 2 ≤ k.val) :
    ∃ C > (0:ℝ), ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d) {m : ℝ}, 0 < m →
      (∀ i < k, m ≤ p.l i) → ∀ D : E ≃ₗ[ℝ] E,
      (∀ x, D x = m⁻¹ • LinearMap.adjoint L.toLinearMap x) →
      (angularMoment μ D.toLinearMap).toReal ≤ C := by
  let V := longPlane v k.val
  obtain ⟨hp,hf⟩ := orthogonal_cylinder_mass μ V (by unfold V; rw [long_plane_rank]; exact hk)
  refine ⟨_,ENNReal.toReal_pos hp.ne' hf,?_⟩
  intro L p m hm hl D hD
  let R := v.equiv p.w (Equiv.refl _)
  rw [← moment_rotate_input μ D R,moment_as_projected_mass]
  apply ENNReal.toReal_mono hf
  rw [Measure.map_apply (show Measurable (R.toLinearEquiv.trans D) from (R.toLinearEquiv.trans D).toContinuousLinearEquiv.continuous.measurable) measurableSet_ball,
    Measure.map_apply V.orthogonalProjectionOnto.continuous.measurable measurableSet_ball]
  apply measure_mono
  intro x hx
  have h : ‖D (R x)‖ < 1 := mem_ball_zero_iff.mp hx
  rw [hD,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le,
    inv_mul_lt_iff₀ hm,mul_one] at h
  apply mem_ball_zero_iff.mpr
  apply lt_of_mul_lt_mul_left _ hm.le
  rw [mul_one]
  exact (rotated_long_bound v p k hm hl x).trans_lt h

end P21481
