import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem adjoint_pointwise_limit {J : E →ₗ[ℝ] E} {ι : Type*} {l : Filter ι}
    {A : ι → E →ₗ[ℝ] E} (ha : ∀ v, Tendsto (fun i => A i v) l (𝓝 (J v))) (x : E) :
    Tendsto (fun i => LinearMap.adjoint (A i) x) l (𝓝 (LinearMap.adjoint J x)) := by
  let e := stdOrthonormalBasis ℝ E
  have he (B : E →ₗ[ℝ] E) :
      (∑ k, ⟪B (e k),x⟫ • e k) = LinearMap.adjoint B x := by
    simpa only [LinearMap.adjoint_inner_right] using e.sum_repr' (LinearMap.adjoint B x)
  have ht := tendsto_finsetSum Finset.univ fun k _ =>
    ((ha (e k)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))).smul (tendsto_const_nhds (x := e k))
  simpa only [he] using ht

theorem adjoint_unit_bound {J : E →ₗ[ℝ] E} {K : ℝ}
    (hj : ∀ v, ‖J v‖ ≤ K * ‖v‖) (x : E) (hx : ‖x‖ = 1) :
    ‖LinearMap.adjoint J x‖ ≤ K := by
  let y := LinearMap.adjoint J x
  have hk : 0 ≤ K := by simpa [hx] using (norm_nonneg _).trans (hj x)
  by_cases hy : y = 0
  · change ‖y‖ ≤ K
    simpa [hy] using hk
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  have he : ⟪J y,x⟫ = ‖y‖ * ‖y‖ := by
    rw [← LinearMap.adjoint_inner_right J]
    exact (real_inner_self_eq_norm_sq y).trans (sq _)
  change ‖y‖ * ‖y‖ ≤ K * ‖y‖
  rw [← he]
  exact (real_inner_le_norm _ _).trans (by rw [hx,mul_one]; exact hj y)

end P21481
