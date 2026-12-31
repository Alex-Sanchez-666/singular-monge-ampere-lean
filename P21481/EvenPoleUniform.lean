import P21481.TwoPoleDistance
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem even_pole_uniform {f : E → ℝ} (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    {e : E} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < 1 → ‖x - ⟪e,x⟫ • e‖ ≤ δ →
      |f x - f (‖x‖ • e)| < ε := by
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:E) 1).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨r/4,by positivity,?_⟩
  intro x hx hδ
  have hx' := mem_closedBall_zero_iff.mpr hx.le
  have hn : ‖‖x‖ • e‖ = ‖x‖ := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [← Real.dist_eq]
  rcases two_pole_distance he x with h₁|h₂
  · exact h _ hx' _ (mem_closedBall_zero_iff.mpr (hn.trans_le hx.le)) (by linarith)
  rw [← heven (‖x‖ • e)]
  exact h _ hx' _ (mem_closedBall_zero_iff.mpr (by rw [norm_neg,hn]; exact hx.le)) (by linarith)
end P21481
