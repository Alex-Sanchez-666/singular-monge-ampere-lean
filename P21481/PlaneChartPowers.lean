import P21481.PlaneChartSlope
open Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_chart_powers {V : Submodule ℝ E} (h : PlaneTransverse f V)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (e : E) (he : ‖e‖ = 1) (w : Vᗮ) (hw : ‖w‖ = 1) (n : ℕ) (hn : 0 < n) :
    ∃ D ≥ (0:ℝ), ∀ x y : ℝ,
      |planeGradient f e (w:E) (w:E) (x,y)|^n ≤ D*(1+|x|+|y|) := by
  obtain ⟨A,hA,ha⟩ := h n hn
  refine ⟨A,hA.le,?_⟩
  intro x y
  let z := planeChart e (w:E) (x,y)
  have hg := gradient_slope isOpen_univ hc (mem_univ z) (hd z)
  have hz : ‖z‖ ≤ |x|+|y| := by
    apply (norm_add_le (x • e) (y • (w:E))).trans
    rw [norm_smul,norm_smul,he,show ‖(w:E)‖ = 1 from hw,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_one]
  exact (ha z _ hg w hw).trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)
end P21481
