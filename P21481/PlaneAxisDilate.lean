import P21481.PlaneChartInverseBound
open Filter Topology Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_axis_dilate {V : Submodule ℝ E} (h : PlaneGrowthData f V)
    (e : V) (he : ‖e‖ = 1) (a : ℝ) :
    Tendsto (fun r : ℝ => f ((a*r) • (e:E))/sphereMaximum f r) atTop (𝓝 (a^2)) := by
  have h1 := h.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (a • (e:E)))
  rw [map_smul,V.orthogonalProjectionOnto_mem_subspace_eq_self,norm_smul,he,mul_one,
    Real.norm_eq_abs,Real.rpow_two,sq_abs] at h1
  simpa only [smul_smul,mul_comm a] using h1
end P21481
