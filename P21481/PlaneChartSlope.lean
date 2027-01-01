import P21481.PlaneGrowthData
import P21481.PlaneChartGreen
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}


def PlaneClassical (f : E → ℝ) (e w : E) (c : ℝ) : Prop :=
  let X := planeGradient f e w e
  let Y := planeGradient f e w w
  PlaneHessian c X Y ∧ (∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))

theorem plane_chart_slope {V : Submodule ℝ E} (h : PlaneTransverse f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (e : E) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1)
    {c : ℝ} (hr : PlaneClassical f e (w:E) c) :
    PlaneRegularInput f e (w:E) c := by
  obtain ⟨A,hA,ha⟩ := h 8 (by norm_num)
  refine ⟨hr.1,hr.2,A,hA.le,?_⟩
  intro x y
  let z := planeChart e (w:E) (x,y)
  have hg := gradient_slope isOpen_univ hc (mem_univ z) (hd z)
  have hz : ‖z‖ ≤ |x|+|y| := by
    apply (norm_add_le (x • e) (y • (w:E))).trans
    rw [norm_smul,norm_smul,he,show ‖(w:E)‖ = 1 from hw,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_one]
  exact (ha z _ hg w hw).trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)

end
end P21481
