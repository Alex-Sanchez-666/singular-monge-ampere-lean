import P21481.AxisStretch
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped InnerProductSpace

omit [Nontrivial E] in
theorem cylinder_haar_growth (K : Submodule ℝ E) {A : Set E} {B R : ℝ}
    (hR : 0 < R) (hb : ∀ x ∈ A, ‖x - K.starProjection x‖ ≤ B)
    (hr : ∀ x ∈ A, ‖x‖ ≤ R*2) :
    μ A ≤ ENNReal.ofReal (R ^ Module.finrank ℝ K) * μ (closedBall (0:E) (B+2)) := by
  have hi : A ⊆ axisStretch K R '' closedBall (0:E) (B+2) := by
    intro x hx
    let p := K.orthogonalProjectionOnto x
    let y := x - (p:E) + R⁻¹ • (p:E)
    refine ⟨y,mem_closedBall_zero_iff.mpr ?_,?_⟩
    · apply (norm_add_le _ _).trans
      refine add_le_add (hb x hx) ?_
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,inv_mul_le_iff₀ hR]
      exact (K.norm_orthogonalProjectionOnto_apply_le x).trans (hr x hx)
    have hy : K.orthogonalProjectionOnto y = R⁻¹ • p := by
      unfold y
      rw [map_add,map_sub,map_smul,K.orthogonalProjectionOnto_mem_subspace_eq_self]
      change p - p + R⁻¹ • p = _
      rw [sub_self,zero_add]
    rw [axisStretch_apply,hy]
    change x - (p:E) + R⁻¹ • (p:E) + (R-1) • (R⁻¹ • (p:E)) = x
    rw [smul_smul,sub_mul,mul_inv_cancel₀ hR.ne',one_mul]
    module
  apply (measure_mono hi).trans_eq
  rw [μ.addHaar_image_linearMap,axisStretch_det,abs_of_pos (pow_pos hR _)]
end P21481
