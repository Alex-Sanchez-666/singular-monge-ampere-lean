import P21481.PlaneChart
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}


omit [FiniteDimensional ℝ E] in
theorem plane_chart_midpoint (hs : StrictConvexOn ℝ univ f)
    {e : E} (he : ‖e‖ = 1) (w : E) (x t y : ℝ) (hx : x < t) :
    2*f (planeChart e w ((x+t)/2,y)) <
      f (planeChart e w (x,y)) + f (planeChart e w (t,y)) := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have hne : planeChart e w (x,y) ≠ planeChart e w (t,y) := by
    intro h
    exact hx.ne (smul_left_injective ℝ he0 (add_right_cancel h))
  have h := hs.2 (mem_univ _) (mem_univ _) hne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hm : (1/2:ℝ) • planeChart e w (x,y) + (1/2:ℝ) • planeChart e w (t,y) =
      planeChart e w ((x+t)/2,y) := by
    simp only [planeChart,smul_add,smul_smul]
    rw [add_add_add_comm,← add_smul,← add_smul]
    congr 2 <;> ring
  rw [hm,smul_eq_mul,smul_eq_mul] at h
  linarith

end
end P21481
