import P21481.PlaneGrowthData
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open scoped InnerProductSpace Pointwise

theorem plane_growth_unique {f : E → ℝ} {V W : Submodule ℝ E}
    (h : PlaneGrowthData f V) (g : PlaneGrowthData f W) : V = W := by
  have he : Vᗮ = Wᗮ := by
    ext x
    have ht := tendsto_nhds_unique
      (h.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
      (g.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
    rw [Real.rpow_two,Real.rpow_two] at ht
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff,
      ← Submodule.orthogonalProjectionOnto_eq_zero_iff]
    simpa only [sq_eq_zero_iff,norm_eq_zero] using (show (‖V.orthogonalProjectionOnto x‖^2 = 0 ↔ ‖W.orthogonalProjectionOnto x‖^2 = 0) by rw [ht])
  simpa only [Submodule.orthogonal_orthogonal] using congrArg (fun S : Submodule ℝ E => Sᗮ) he
end P21481
