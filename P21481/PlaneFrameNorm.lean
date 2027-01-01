import P21481.PlaneChartSlope
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem plane_frame_norm {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪e,w⟫ = 0) (x y : ℝ) :
    ‖planeChart e w (x,y)‖ = Real.sqrt (x^2+y^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  simp [planeChart,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,he,hw,Real.norm_eq_abs,sq_abs]

end
end P21481
