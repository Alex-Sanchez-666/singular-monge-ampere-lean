import P21481.RankOneDirections
import P21481.TwoPoleLaw
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem rank_one_pole_image (Q : E →L[ℝ] E) (hQ : ‖Q‖ = 1)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    {e : E} (he : ‖e‖ = 1) (hq : ∀ x, ⟪e,Q x⟫ • e = Q x) :
    Q e = e ∨ Q e = -e := by
  have hn : ‖Q e‖ = 1 := by
    apply le_antisymm
    · simpa only [hQ,he,mul_one] using Q.le_opNorm e
    rw [← hQ]
    apply Q.opNorm_le_bound (norm_nonneg _)
    intro x
    have hi : ⟪e,Q x⟫ = ⟪Q e,x⟫ := by
      change ⟪e,Q.toLinearMap x⟫ = ⟪Q.toLinearMap e,x⟫
      rw [← LinearMap.adjoint_inner_left,hs]
    rw [← hq x,norm_smul,he,mul_one,Real.norm_eq_abs,hi]
    exact abs_real_inner_le_norm _ _
  have hx : Q e ∈ {x : E | x ∈ LinearMap.range Q.toLinearMap ∧ ‖x‖ = 1} := ⟨⟨e,rfl⟩,hn⟩
  rw [rank_one_directions Q hQ he hq] at hx
  exact hx

omit [BorelSpace E] in
theorem rank_one_pole_law_image (Q : E →L[ℝ] E) (hQ : ‖Q‖ = 1)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    {e : E} (he : ‖e‖ = 1) (hq : ∀ x, ⟪e,Q x⟫ • e = Q x) :
    twoPoleLaw (Q e) = twoPoleLaw e := by
  rcases rank_one_pole_image Q hQ hs he hq with h|h
  · rw [h]
  rw [h]
  simp only [twoPoleLaw,smul_neg,neg_neg,add_comm]
end P21481
