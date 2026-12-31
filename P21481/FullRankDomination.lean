import P21481.DyadicGauge
import P21481.GaugePowerLevels
import P21481.ProjectedBallOfScalar
import P21481.PhysicalLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem full_rank_domination (D : ℕ → E →L[ℝ] E) (Q : E →L[ℝ] E)
    (hr : LinearMap.range Q.toLinearMap = ⊤) (hq : Tendsto D atTop (𝓝 Q)) :
    ∀ᶠ i in atTop, ∀ x, ‖Q x‖ ≤ 2 * ‖D i x‖ := by
  have hs := LinearMap.range_eq_top.mp hr
  let e := LinearEquiv.ofBijective Q.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let A := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have ht : Tendsto (fun i => ‖Q - D i‖ * ‖A‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := Q)).sub hq).norm.mul_const ‖A‖
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi x
  have h1 : ‖x‖ ≤ ‖A‖ * ‖Q x‖ := by
    have ha : A (Q x) = x := e.symm_apply_apply x
    have h := A.le_opNorm (Q x)
    rw [ha] at h
    exact h
  have h2 : ‖Q x - D i x‖ ≤ 1/2 * ‖Q x‖ := by
    refine ((Q - D i).le_opNorm x).trans ?_
    apply (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)
  linarith [norm_sub_norm_le (Q x) (D i x)]

end P21481
