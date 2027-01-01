import P21481.ExpandingSlabMass
import P21481.LongMomentUpper
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable {d : ℕ} [NeZero d] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem slab_moment_upper (v : OrthonormalBasis (Fin d) ℝ E)
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ t ≥ (1:ℝ), ∀ {L : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
      {m : ℝ}, 0 < m → m ≤ p.l 0 → (∀ i, m ≤ B*t*p.l i) →
      ∀ D : E ≃ₗ[ℝ] E, (∀ x, D x = m⁻¹ • LinearMap.adjoint L.toLinearMap x) →
      (angularMoment μ D.toLinearMap).toReal ≤ C*(1+Real.log t) := by
  obtain ⟨C,hC,h⟩ := expanding_slab_mass μ (v.norm_eq_one 0) hB
  refine ⟨C,hC,?_⟩
  intro t ht L p m hm h0 hl D hD
  let R := v.equiv p.w (Equiv.refl _)
  rw [← moment_rotate_input μ D R,moment_as_projected_mass]
  rw [Measure.map_apply (show Measurable (R.toLinearEquiv.trans D) from
    (R.toLinearEquiv.trans D).toContinuousLinearEquiv.continuous.measurable) measurableSet_ball]
  apply h t ht
  intro x hx
  have hu : ‖D (R x)‖ < 1 := mem_ball_zero_iff.mp hx
  rw [hD,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le,
    inv_mul_lt_iff₀ hm,mul_one] at hu
  let A := LinearMap.adjoint L.toLinearMap
  have ht' := zero_lt_one.trans_le ht
  have hb := mul_pos hB ht'
  constructor
  · have hle : m * ‖R x‖ ≤ B*t * ‖A (R x)‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,axis_norm_sq (v:=p.w) (w:=p.v) (l:=p.l) p.backward,
        ← p.w.sum_sq_inner_right,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow (p.l i),← mul_assoc,← mul_pow (B*t)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hl i) 2) (sq_nonneg _)
    rw [R.norm_map] at hle
    apply lt_of_mul_lt_mul_left _ hm.le
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hu hb).trans_eq (mul_comm _ _))
  have hi := (abs_real_inner_le_norm (p.v 0) (A (R x)))
  rw [p.v.norm_eq_one,one_mul,axis_component (v:=p.w) (w:=p.v) (l:=p.l) p.backward,
    abs_mul,abs_of_pos (p.pos _),← show R (v 0) = p.w 0 by simp [R],R.inner_map_map] at hi
  apply le_of_mul_le_mul_left _ (p.pos 0)
  rw [mul_one]
  exact hi.trans (hu.le.trans h0)

end P21481
