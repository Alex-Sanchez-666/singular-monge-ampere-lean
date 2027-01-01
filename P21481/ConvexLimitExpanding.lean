import P21481.ConvexFamilySubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem convex_limit_expanding {F : ℕ → E → ℝ} {U : E → ℝ}
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (U x)))
    (hc : ∀ R : ℝ, ∀ᶠ i in atTop, ConvexOn ℝ (ball (0:E) R) (F i)) :
    ConvexOn ℝ univ U := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  apply le_of_tendsto_of_tendsto (ht (a • x + b • y))
    (((ht x).const_smul a).add ((ht y).const_smul b))
  filter_upwards [hc (‖x‖+‖y‖+1)] with i hi
  exact hi.2 (mem_ball.mpr (by rw [dist_zero_right]; linarith [norm_nonneg y]))
    (mem_ball.mpr (by rw [dist_zero_right]; linarith [norm_nonneg x])) ha hb hab

end P21481
