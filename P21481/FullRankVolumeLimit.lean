import P21481.DyadicGauge
import P21481.GaugePowerLevels
import P21481.ProjectedBallOfScalar
import P21481.PhysicalLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem full_rank_volume_limit (L : ℕ → E ≃ₗ[ℝ] E) {l : ℕ → ℝ} (hl : ∀ i, 0 < l i)
    (Q : E →L[ℝ] E) (hr : LinearMap.range Q.toLinearMap = ⊤)
    (hq : Tendsto (fun i => (l i)⁻¹ • (L i).toContinuousLinearEquiv.toContinuousLinearMap)
      atTop (𝓝 Q)) :
    0 < |Q.det| ∧ Tendsto (fun i => volumeFactor (L i) / l i ^ Module.finrank ℝ E)
      atTop (𝓝 |Q.det|) := by
  have hs := LinearMap.range_eq_top.mp hr
  let e := LinearEquiv.ofBijective Q.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  refine ⟨abs_pos.mpr (LinearEquiv.isUnit_det' e).ne_zero,?_⟩
  refine (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hq).abs.congr'
    (Eventually.of_forall fun i => ?_)
  change |LinearMap.det ((l i)⁻¹ • (L i).toLinearMap)| = volumeFactor (L i) / l i ^ Module.finrank ℝ E
  rw [LinearMap.det_smul,abs_mul,abs_pow,abs_inv,abs_of_pos (hl i),inv_pow,div_eq_mul_inv,mul_comm]
  rfl

end P21481
